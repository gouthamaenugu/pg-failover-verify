/-
  PgFailoverVerify.Protocol
  Reconciliation engine (`reconcile`), strict precedence (`INVALID_INPUT > VIOLATION > UNKNOWN > AGREE`),
  run-bound 4-link terminal seal checks, divergence reporting, and sorted witness emission.
  Pure core Lean 4 (zero external dependencies).
-/
import PgFailoverVerify.Spec

namespace PgFailoverVerify

def insertOrd {α : Type} [Ord α] (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if compare x y == .lt then x :: y :: ys
    else y :: insertOrd x ys

def sortByOrd {α : Type} [Ord α] : List α → List α
  | [] => []
  | x :: xs => insertOrd x (sortByOrd xs)

def sortAndDedup {α : Type} [Ord α] [BEq α] (xs : List α) : List α :=
  let sorted := sortByOrd xs
  dedupBy id sorted

def checkBool (ok : Bool) (msg : String) : Option String :=
  if ok then none else some msg

def seqErr (first : Option String) (rest : Unit → Option String) : Option String :=
  match first with
  | some msg => some msg
  | none => rest ()

def validateMarkerBound (b : EvidenceBundle) : Bool :=
  match b.sourceTerminalMarker with
  | none => true
  | some m =>
    if m.runId == b.runId then
      b.sourceEvents.all (fun ev =>
        !onPromotedHistory (bundleForks b) b.promotedTli ev.branchTli ev.commitLsn ||
        ev.commitLsn < m.terminalLsn)
    else true

def validateCore (b : EvidenceBundle) : Option String :=
  seqErr (checkBool (!b.runId.isEmpty) "empty run_id") fun _ =>
  seqErr (checkBool (!b.systemId.isEmpty) "empty system_id") fun _ =>
  checkBool (b.promotedTli > 0) "invalid promoted_timeline 0"

def validateForks (b : EvidenceBundle) : Option String :=
  seqErr (checkBool (b.forksList.all fun fe =>
    fe.timeline > 0 && fe.parentTimeline > 0 && fe.parentTimeline < fe.timeline)
    "invalid or cyclic fork ancestry entry") fun _ =>
  checkBool (b.forksList.all fun e1 => b.forksList.all fun e2 =>
    !(e1.timeline == e2.timeline) || (e1.parentTimeline == e2.parentTimeline && e1.forkLsn == e2.forkLsn))
    "conflicting fork ancestry entries for timeline"

def validateSource (b : EvidenceBundle) : Option String :=
  seqErr (checkBool (b.sourceEvents.all fun ev => ev.systemId == b.systemId && ev.branchTli > 0)
    "source event system_id mismatch or timeline 0") fun _ =>
  checkBool (b.sourceEvents.all fun e1 => b.sourceEvents.all fun e2 =>
    !(sourceCanonicalKey (bundleForks b) e1 == sourceCanonicalKey (bundleForks b) e2) ||
    (e1.correlationKey == e2.correlationKey && e1.digest == e2.digest && e1.clientAcked == e2.clientAcked))
    "fork prefix conflict: diverging payloads at identical canonical pre-fork coordinate"

def validateSink (b : EvidenceBundle) : Option String :=
  seqErr (checkBool (b.sinkCommits.all fun sc => !sc.receiptId.sinkSystemId.isEmpty && sc.receiptId.sinkTimeline > 0)
    "invalid sink WalReceiptId") fun _ =>
  checkBool (b.sinkCommits.all fun s1 => b.sinkCommits.all fun s2 =>
    !(s1.receiptId == s2.receiptId) || (s1.correlationKey == s2.correlationKey && s1.digest == s2.digest))
    "conflicting sink payload for identical WalReceiptId"

def validateSeals (b : EvidenceBundle) : Option String :=
  seqErr (checkBool (allNoDup b.partitionSet) "duplicate partition in partition_set") fun _ =>
  seqErr (checkBool (b.kafkaPartitionSeals.all fun r => !(r.runId == b.runId) || r.terminalNextOffset == r.terminalOffset + 1)
    "kafka partition seal terminal_next_offset != terminal_offset + 1") fun _ =>
  seqErr (checkBool (b.kafkaPartitionSeals.all fun r1 => b.kafkaPartitionSeals.all fun r2 =>
    !(r1.runId == b.runId && r2.runId == b.runId && r1.partition == r2.partition) || (r1 == r2))
    "conflicting kafka partition terminal seals for same run_id and partition") fun _ =>
  checkBool (validateMarkerBound b) "source effect is at or beyond its terminal marker"

def validateInput (b : EvidenceBundle) : Option String :=
  seqErr (validateCore b) fun _ =>
  seqErr (validateForks b) fun _ =>
  seqErr (validateSource b) fun _ =>
  seqErr (validateSink b) fun _ =>
  validateSeals b

def checkAttributableBool (b : EvidenceBundle) : Bool :=
  (survivingSrcDedup b).all (fun ev => ev.correlationKey.isSome) &&
  (divergentClientAckDedup b).all (fun ev => ev.correlationKey.isSome) &&
  (sinkCommitsDedup b).all (fun sc => sc.correlationKey.isSome) &&
  allNoDup ((survivingSrcDedup b).filterMap (fun ev => ev.correlationKey))

def collectSealUnknownReasons (b : EvidenceBundle) : List UnknownReason :=
  let ancReason := if !b.ancestryValid then [.invalidAncestry] else []
  let srcCapReason := if !b.sourceCaptureComplete then [.missingSourceCapture] else []
  let sinkCapReason := if !b.sinkCaptureComplete then [.missingSinkCapture] else []
  let markerReasons :=
    match b.sourceTerminalMarker with
    | some m =>
      if m.runId == b.runId && m.markerSeq > 0 && m.terminalLsn > 0 then []
      else [.missingSourceTerminalMarker]
    | none => [.missingSourceTerminalMarker]
  let partSealReasons :=
    if b.partitionSet.isEmpty then [.missingKafkaPartitionSeal 0]
    else
      match b.sourceTerminalMarker with
      | some m =>
        if m.runId == b.runId && m.markerSeq > 0 && m.terminalLsn > 0 then
          b.partitionSet.filterMap (fun p =>
            match b.kafkaPartitionSeals.find? (fun r =>
              r.runId == b.runId && r.partition == p &&
              r.sourceTerminalLsn == m.terminalLsn && r.producerAcked &&
              r.terminalNextOffset == r.terminalOffset + 1) with
            | some _ => none
            | none => some (.missingKafkaPartitionSeal p))
        else
          b.partitionSet.map .missingKafkaPartitionSeal
      | none => b.partitionSet.map .missingKafkaPartitionSeal
  let terminalsBound := !b.partitionSet.isEmpty && partSealReasons.isEmpty
  let barrierBound :=
    match b.sinkBarrier with
    | some sb =>
      sb.runId == b.runId &&
      sb.terminalOffsetsDigest == expectedTerminalOffsetsDigest b &&
      sb.barrierCommitLsn > 0 &&
      b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn < sb.barrierCommitLsn)
    | none => false
  let barrierReasons := if barrierBound then [] else [.missingSinkBarrier]
  let consumerReasons :=
    if terminalsBound && barrierBound then
      match b.sourceTerminalMarker, b.sinkBarrier with
      | some m, some sb =>
        b.partitionSet.filterMap (fun p =>
          match b.kafkaPartitionSeals.find? (fun r =>
            r.runId == b.runId && r.partition == p &&
            r.sourceTerminalLsn == m.terminalLsn && r.producerAcked &&
            r.terminalNextOffset == r.terminalOffset + 1) with
          | some r =>
            if sb.consumerOffsets.any (fun co => co.partition == p && co.committedOffset ≥ r.terminalNextOffset) then
              none
            else some (.missingConsumerOffset p)
          | none => none)
      | _, _ => []
    else []
  let drainOk :=
    match b.sinkBarrier, b.sinkWalDrain with
    | some sb, some sw =>
      sb.runId == b.runId && sb.barrierCommitLsn > 0 &&
      sw.runId == b.runId && sw.drainedLsn ≥ sb.barrierCommitLsn &&
      b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn ≤ sw.drainedLsn)
    | _, _ => false
  let drainReason := if drainOk then [] else [.sinkDrainLag]
  ancReason ++ srcCapReason ++ sinkCapReason ++ markerReasons ++ partSealReasons ++
    barrierReasons ++ consumerReasons ++ drainReason

def collectUnknownReasons (b : EvidenceBundle) : List UnknownReason :=
  let attrReason := if !checkAttributableBool b then [.unattributable] else []
  sortAndDedup (attrReason ++ collectSealUnknownReasons b)

def collectMissingWitnesses (b : EvidenceBundle) : List ViolationWitness :=
  if isSealedBool b then
    let srcKeys := sortAndDedup ((survivingSrcDedup b).filterMap (fun ev => ev.correlationKey))
    srcKeys.filterMap (fun k =>
      if (sinkCommitsForKey b k).isEmpty then some (.missingEffect k) else none)
  else []

def collectDuplicateWitnesses (b : EvidenceBundle) : List ViolationWitness :=
  if b.ancestryValid && (b.sourceCaptureComplete || b.uniqueWorkloadKeys) then
    let sinkKeys := sortAndDedup ((sinkCommitsDedup b).filterMap (fun sc => sc.correlationKey))
    sinkKeys.filterMap (fun k =>
      if !(survivingSrcForKey b k).isEmpty && (sinkCommitsForKey b k).length ≥ 2 then
        some (.duplicateEffect k)
      else none)
  else []

def collectDigestWitnesses (b : EvidenceBundle) : List ViolationWitness :=
  if b.ancestryValid && (b.sourceCaptureComplete || b.uniqueWorkloadKeys) then
    let srcKeys := sortAndDedup ((survivingSrcDedup b).filterMap (fun ev => ev.correlationKey))
    srcKeys.filterMap (fun k =>
      match (survivingSrcForKey b k).head? with
      | some ev =>
        if (sinkCommitsForKey b k).any (fun sc => sc.digest != ev.digest) then
          some (.digestMismatch k)
        else none
      | none => none)
  else []

def collectOrphanWitnesses (b : EvidenceBundle) : List ViolationWitness :=
  if b.ancestryValid && b.sourceCaptureComplete then
    let sinkKeys := sortAndDedup ((sinkCommitsDedup b).filterMap (fun sc => sc.correlationKey))
    sinkKeys.filterMap (fun k =>
      if (survivingSrcForKey b k).isEmpty && !(sinkCommitsForKey b k).isEmpty then
        some (.orphanSinkEffect k)
      else none)
  else []

def collectDivergentWitnesses (b : EvidenceBundle) : List ViolationWitness :=
  if b.ancestryValid then
    (divergentClientAckDedup b).filterMap (fun ev => ev.correlationKey.map .clientAckDivergence)
  else []

def collectViolations (b : EvidenceBundle) : List ViolationWitness :=
  sortAndDedup
    (collectMissingWitnesses b ++
     collectDuplicateWitnesses b ++
     collectDigestWitnesses b ++
     collectOrphanWitnesses b ++
     collectDivergentWitnesses b)

/-- Reconcile an `EvidenceBundle` with strict precedence:
    `INVALID_INPUT > VIOLATION > UNKNOWN > AGREE`. -/
def reconcile (b : EvidenceBundle) : Verdict :=
  match validateInput b with
  | some msg => .invalidInput msg
  | none =>
    if !checkAttributableBool b then
      .unknown (collectUnknownReasons b)
    else
      let ws := collectViolations b
      if !ws.isEmpty then
        .violation ws
      else if !isSealedBool b then
        .unknown (collectUnknownReasons b)
      else
        .agree

def computeDivergenceReport (b : EvidenceBundle) : DivergenceReport :=
  let srcDedup := survivingSrcDedup b
  let sinkDedup := sinkCommitsDedup b
  let divKeys := sortAndDedup ((divergentClientAckDedup b).filterMap (fun ev => ev.correlationKey))
  let srcKeys := sortAndDedup (srcDedup.filterMap (fun ev => ev.correlationKey))
  let sinkKeys := sortAndDedup (sinkDedup.filterMap (fun sc => sc.correlationKey))
  let orphans := sortAndDedup (sinkKeys.filter (fun k => (survivingSrcForKey b k).isEmpty))
  let missing := sortAndDedup (srcKeys.filter (fun k => (sinkCommitsForKey b k).isEmpty))
  let dups := sortAndDedup (sinkKeys.filter (fun k => (sinkCommitsForKey b k).length ≥ 2))
  let mismatches := sortAndDedup (srcKeys.filter (fun k =>
    match (survivingSrcForKey b k).head? with
    | some ev => (sinkCommitsForKey b k).any (fun sc => sc.digest != ev.digest)
    | none => false))
  let survAgree :=
    checkAttributableBool b &&
    orphans.isEmpty && missing.isEmpty && dups.isEmpty && mismatches.isEmpty
  { survivingAgree := survAgree
    clientAckDivergence := divKeys
    orphanSinkEffects := orphans
    missingSurvivingEffects := missing
    duplicateSinkEffects := dups
    digestMismatches := mismatches }

def verdictExitCode : Verdict → UInt32
  | .agree => 0
  | .violation _ => 1
  | .unknown _ => 2
  | .invalidInput _ => 3

end PgFailoverVerify
