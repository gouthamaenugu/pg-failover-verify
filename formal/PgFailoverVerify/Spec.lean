/-
  PgFailoverVerify.Spec
  Frozen core specifications for PostgreSQL 18 + Kafka failover CDC verification.
  Pure core Lean 4 (zero external dependencies).
-/
import PgFailoverVerify.Sha256

namespace PgFailoverVerify

abbrev SystemId := String
abbrev TimelineId := Nat
abbrev LSN := Nat
abbrev TxSeq := Nat
abbrev CorrelationKey := Nat
abbrev EffectDigest := String

structure WalReceiptId where
  sinkSystemId : SystemId
  sinkTimeline : TimelineId
  sinkCommitLsn : LSN
  ordinal : TxSeq

@[simp] instance : BEq WalReceiptId where
  beq a b :=
    a.sinkSystemId == b.sinkSystemId &&
    a.sinkTimeline == b.sinkTimeline &&
    a.sinkCommitLsn == b.sinkCommitLsn &&
    a.ordinal == b.ordinal

structure CanonicalEventKey where
  systemId : SystemId
  originTimeline : TimelineId
  commitLsn : LSN
  ordinal : TxSeq

@[simp] instance : BEq CanonicalEventKey where
  beq a b :=
    a.systemId == b.systemId &&
    a.originTimeline == b.originTimeline &&
    a.commitLsn == b.commitLsn &&
    a.ordinal == b.ordinal

structure RawWalCoord where
  systemId : SystemId
  commitLsn : LSN
  ordinal : TxSeq

abbrev ForkMap := TimelineId → Option (TimelineId × LSN)

structure ForkEntry where
  timeline : TimelineId
  parentTimeline : TimelineId
  forkLsn : LSN

@[simp] instance : BEq ForkEntry where
  beq a b :=
    a.timeline == b.timeline &&
    a.parentTimeline == b.parentTimeline &&
    a.forkLsn == b.forkLsn

def forkMapOfList (entries : List ForkEntry) : ForkMap :=
  fun t =>
    (entries.find? (fun e => e.timeline == t)).map (fun e => (e.parentTimeline, e.forkLsn))

def originTimelineAux : Nat → ForkMap → TimelineId → LSN → TimelineId
  | 0, _, tli, _ => tli
  | fuel + 1, forks, tli, lsn =>
    match forks tli with
    | some (parent, forkLsn) =>
      if lsn ≤ forkLsn then originTimelineAux fuel forks parent lsn else tli
    | none => tli

/-- Walk the fork ancestry map backward while `commitLsn ≤ forkLsn`. -/
def originTimeline (forks : ForkMap) (connTimeline : TimelineId) (commitLsn : LSN) : TimelineId :=
  originTimelineAux connTimeline forks connTimeline commitLsn

/-- Independent logical change identity (not defined via the exported key). -/
structure LogicalChange where
  changeId : Nat
  correlationKey : Option CorrelationKey
  digest : EffectDigest

structure PhysicalWalRecord where
  systemId : SystemId
  branchTli : TimelineId
  commitLsn : LSN
  ordinal : TxSeq
  change : LogicalChange

structure PhysicalWal where
  systemId : SystemId
  forks : ForkMap
  records : List PhysicalWalRecord

def rawCoordOfRecord (r : PhysicalWalRecord) : RawWalCoord :=
  { systemId := r.systemId, commitLsn := r.commitLsn, ordinal := r.ordinal }

def canonicalKeyOfRecord (forks : ForkMap) (r : PhysicalWalRecord) : CanonicalEventKey :=
  { systemId := r.systemId
    originTimeline := originTimeline forks r.branchTli r.commitLsn
    commitLsn := r.commitLsn
    ordinal := r.ordinal }

def ForkAcyclic (forks : ForkMap) : Prop :=
  ∀ t p f, forks t = some (p, f) → p < t

def IsOriginRecord (forks : ForkMap) (r : PhysicalWalRecord) : Prop :=
  ∀ p f, forks r.branchTli = some (p, f) → f < r.commitLsn

/-- Whenever branch `t2` forks from `t1` at `forkLsn`, all WAL records on `t2` with
    `commitLsn ≤ forkLsn` project identically (`LogicalChange`) onto `t1`. -/
def ForkPrefixConsistent (wal : PhysicalWal) : Prop :=
  ∀ t2 t1 forkLsn, wal.forks t2 = some (t1, forkLsn) →
    ∀ r2 ∈ wal.records, r2.branchTli = t2 → r2.commitLsn ≤ forkLsn →
      ∃ r1 ∈ wal.records,
        r1.branchTli = t1 ∧
        r1.commitLsn = r2.commitLsn ∧
        r1.ordinal = r2.ordinal ∧
        r1.change = r2.change

def BranchCoordUnique (wal : PhysicalWal) : Prop :=
  ∀ r1 ∈ wal.records, ∀ r2 ∈ wal.records,
    r1.branchTli = r2.branchTli →
    r1.commitLsn = r2.commitLsn →
    r1.ordinal = r2.ordinal →
    r1.change = r2.change

def UniqueOriginChange (wal : PhysicalWal) : Prop :=
  ∀ o1 ∈ wal.records, ∀ o2 ∈ wal.records,
    IsOriginRecord wal.forks o1 →
    IsOriginRecord wal.forks o2 →
    o1.change.changeId = o2.change.changeId →
    o1.branchTli = o2.branchTli ∧ o1.commitLsn = o2.commitLsn ∧ o1.ordinal = o2.ordinal

def ValidPhysicalWal (wal : PhysicalWal) : Prop :=
  (∀ r ∈ wal.records, r.systemId = wal.systemId) ∧
  ForkAcyclic wal.forks ∧
  BranchCoordUnique wal ∧
  ForkPrefixConsistent wal ∧
  UniqueOriginChange wal

/-! ## Evidence Bundle & Sealing Primitives -/

structure SourceEvent where
  systemId : SystemId
  branchTli : TimelineId
  commitLsn : LSN
  ordinal : TxSeq
  correlationKey : Option CorrelationKey
  digest : EffectDigest
  clientAcked : Bool := true

structure SinkCommit where
  receiptId : WalReceiptId
  correlationKey : Option CorrelationKey
  digest : EffectDigest

structure SourceTerminalMarker where
  runId : String
  markerSeq : Nat
  terminalLsn : LSN

structure PartitionTerminalReceipt where
  runId : String
  partition : Nat
  sourceTerminalLsn : LSN
  terminalOffset : Nat
  terminalNextOffset : Nat
  producerAcked : Bool

@[simp] instance : BEq PartitionTerminalReceipt where
  beq a b :=
    a.runId == b.runId &&
    a.partition == b.partition &&
    a.sourceTerminalLsn == b.sourceTerminalLsn &&
    a.terminalOffset == b.terminalOffset &&
    a.terminalNextOffset == b.terminalNextOffset &&
    a.producerAcked == b.producerAcked

structure PartitionConsumerOffset where
  partition : Nat
  committedOffset : Nat

structure SinkBarrierReceipt where
  runId : String
  terminalOffsetsDigest : String
  barrierCommitLsn : LSN
  consumerOffsets : List PartitionConsumerOffset := []

structure SinkWalReceipt where
  runId : String
  drainedLsn : LSN

structure EvidenceBundle where
  runId : String
  systemId : SystemId
  promotedTli : TimelineId
  forksList : List ForkEntry
  sourceEvents : List SourceEvent
  sinkCommits : List SinkCommit
  sourceCaptureComplete : Bool
  sinkCaptureComplete : Bool
  ancestryValid : Bool
  uniqueWorkloadKeys : Bool := false
  partitionSet : List Nat
  sourceTerminalMarker : Option SourceTerminalMarker
  kafkaPartitionSeals : List PartitionTerminalReceipt
  sinkBarrier : Option SinkBarrierReceipt
  sinkWalDrain : Option SinkWalReceipt

def sourceCanonicalKey (forks : ForkMap) (ev : SourceEvent) : CanonicalEventKey :=
  { systemId := ev.systemId
    originTimeline := originTimeline forks ev.branchTli ev.commitLsn
    commitLsn := ev.commitLsn
    ordinal := ev.ordinal }

/-- `ev` lies on the promoted timeline's surviving history iff its canonical origin timeline
    at `commitLsn` matches the promoted lineage's origin timeline at `commitLsn`. -/
def onPromotedHistory (forks : ForkMap) (promotedTli : TimelineId)
    (branchTli : TimelineId) (commitLsn : LSN) : Bool :=
  originTimeline forks promotedTli commitLsn == originTimeline forks branchTli commitLsn

def dedupByGo {α κ : Type} [BEq κ] (keyFn : α → κ) (seen : List κ) : List α → List α
  | [] => []
  | x :: xs =>
    let k := keyFn x
    if seen.contains k then dedupByGo keyFn seen xs
    else x :: dedupByGo keyFn (k :: seen) xs

def dedupBy {α κ : Type} [BEq κ] (keyFn : α → κ) (xs : List α) : List α :=
  dedupByGo keyFn [] xs

def bundleForks (b : EvidenceBundle) : ForkMap :=
  forkMapOfList b.forksList

def dedupSourceEvents (b : EvidenceBundle) : List SourceEvent :=
  dedupBy (sourceCanonicalKey (bundleForks b)) b.sourceEvents

def survivingSrcDedup (b : EvidenceBundle) : List SourceEvent :=
  (dedupSourceEvents b).filter (fun ev =>
    onPromotedHistory (bundleForks b) b.promotedTli ev.branchTli ev.commitLsn)

def divergentClientAckDedup (b : EvidenceBundle) : List SourceEvent :=
  (dedupSourceEvents b).filter (fun ev =>
    ev.clientAcked && !onPromotedHistory (bundleForks b) b.promotedTli ev.branchTli ev.commitLsn)

def sinkCommitsDedup (b : EvidenceBundle) : List SinkCommit :=
  dedupBy (fun sc => sc.receiptId) b.sinkCommits

def rawRowCountSrc (src : List SourceEvent) : Nat := src.length
def rawRowCountSink (sink : List SinkCommit) : Nat := sink.length
def rawRowCount (b : EvidenceBundle) : Nat := b.sinkCommits.length

def survivingSrcForKey (b : EvidenceBundle) (k : CorrelationKey) : List SourceEvent :=
  (survivingSrcDedup b).filter (fun ev => ev.correlationKey == some k)

def sinkCommitsForKey (b : EvidenceBundle) (k : CorrelationKey) : List SinkCommit :=
  (sinkCommitsDedup b).filter (fun sc => sc.correlationKey == some k)

/-! ## Verdict, Witnesses, Unknown Reasons, DivergenceReport -/

inductive ViolationWitness where
  | missingEffect (key : CorrelationKey)
  | duplicateEffect (key : CorrelationKey)
  | digestMismatch (key : CorrelationKey)
  | orphanSinkEffect (key : CorrelationKey)
  | clientAckDivergence (key : CorrelationKey)

def ViolationWitness.tag : ViolationWitness → Nat
  | .missingEffect _ => 0
  | .duplicateEffect _ => 1
  | .digestMismatch _ => 2
  | .orphanSinkEffect _ => 3
  | .clientAckDivergence _ => 4

def ViolationWitness.keyVal : ViolationWitness → CorrelationKey
  | .missingEffect k => k
  | .duplicateEffect k => k
  | .digestMismatch k => k
  | .orphanSinkEffect k => k
  | .clientAckDivergence k => k

def ViolationWitness.ofPair : Nat × Nat → Option ViolationWitness
  | (0, k) => some (.missingEffect k)
  | (1, k) => some (.duplicateEffect k)
  | (2, k) => some (.digestMismatch k)
  | (3, k) => some (.orphanSinkEffect k)
  | (4, k) => some (.clientAckDivergence k)
  | _ => none

instance : BEq ViolationWitness where
  beq a b := a.tag == b.tag && a.keyVal == b.keyVal

instance : Ord ViolationWitness where
  compare a b :=
    match compare a.tag b.tag with
    | .eq => compare a.keyVal b.keyVal
    | o => o

inductive UnknownReason where
  | unattributable
  | invalidAncestry
  | missingSourceCapture
  | missingSourceTerminalMarker
  | missingKafkaPartitionSeal (partition : Nat)
  | missingSinkBarrier
  | missingConsumerOffset (partition : Nat)
  | missingSinkCapture
  | sinkDrainLag

def UnknownReason.pair : UnknownReason → Nat × Nat
  | .unattributable => (0, 0)
  | .invalidAncestry => (1, 0)
  | .missingSourceCapture => (2, 0)
  | .missingSourceTerminalMarker => (3, 0)
  | .missingKafkaPartitionSeal p => (4, p)
  | .missingSinkBarrier => (5, 0)
  | .missingConsumerOffset p => (6, p)
  | .missingSinkCapture => (7, 0)
  | .sinkDrainLag => (8, 0)

def UnknownReason.ofPair : Nat × Nat → Option UnknownReason
  | (0, 0) => some .unattributable
  | (1, 0) => some .invalidAncestry
  | (2, 0) => some .missingSourceCapture
  | (3, 0) => some .missingSourceTerminalMarker
  | (4, p) => some (.missingKafkaPartitionSeal p)
  | (5, 0) => some .missingSinkBarrier
  | (6, p) => some (.missingConsumerOffset p)
  | (7, 0) => some .missingSinkCapture
  | (8, 0) => some .sinkDrainLag
  | _ => none

instance : BEq UnknownReason where
  beq a b := a.pair.1 == b.pair.1 && a.pair.2 == b.pair.2

instance : Ord UnknownReason where
  compare a b :=
    match compare a.pair.1 b.pair.1 with
    | .eq => compare a.pair.2 b.pair.2
    | o => o

inductive Verdict where
  | agree
  | violation (witnesses : List ViolationWitness)
  | unknown (reasons : List UnknownReason)
  | invalidInput (message : String)
  deriving BEq

structure DivergenceReport where
  survivingAgree : Bool
  clientAckDivergence : List CorrelationKey
  orphanSinkEffects : List CorrelationKey
  missingSurvivingEffects : List CorrelationKey
  duplicateSinkEffects : List CorrelationKey
  digestMismatches : List CorrelationKey

/-! ## Validity, Attributability, Run-Bound 4-Link Sealing, & Raw Agreement -/

def allNoDup {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !xs.contains x && allNoDup xs

def ValidInput (b : EvidenceBundle) : Prop :=
  b.runId ≠ "" ∧
  b.systemId ≠ "" ∧
  b.promotedTli > 0 ∧
  (∀ fe ∈ b.forksList, fe.timeline > 0 ∧ fe.parentTimeline > 0 ∧ fe.parentTimeline < fe.timeline) ∧
  (∀ e1 ∈ b.forksList, ∀ e2 ∈ b.forksList,
    e1.timeline = e2.timeline → e1.parentTimeline = e2.parentTimeline ∧ e1.forkLsn = e2.forkLsn) ∧
  (∀ ev ∈ b.sourceEvents, ev.systemId = b.systemId ∧ ev.branchTli > 0) ∧
  (∀ e1 ∈ b.sourceEvents, ∀ e2 ∈ b.sourceEvents,
    sourceCanonicalKey (bundleForks b) e1 = sourceCanonicalKey (bundleForks b) e2 →
    e1.correlationKey = e2.correlationKey ∧ e1.digest = e2.digest ∧ e1.clientAcked = e2.clientAcked) ∧
  (∀ sc ∈ b.sinkCommits, sc.receiptId.sinkSystemId ≠ "" ∧ sc.receiptId.sinkTimeline > 0) ∧
  (∀ s1 ∈ b.sinkCommits, ∀ s2 ∈ b.sinkCommits,
    s1.receiptId = s2.receiptId →
    s1.correlationKey = s2.correlationKey ∧ s1.digest = s2.digest) ∧
  allNoDup b.partitionSet = true ∧
  (∀ r ∈ b.kafkaPartitionSeals, r.runId = b.runId → r.terminalNextOffset = r.terminalOffset + 1) ∧
  (∀ r1 ∈ b.kafkaPartitionSeals, ∀ r2 ∈ b.kafkaPartitionSeals,
    r1.runId = b.runId → r2.runId = b.runId → r1.partition = r2.partition → r1 = r2) ∧
  (∀ m, b.sourceTerminalMarker = some m → m.runId = b.runId →
    ∀ ev ∈ b.sourceEvents,
      onPromotedHistory (bundleForks b) b.promotedTli ev.branchTli ev.commitLsn = true →
      ev.commitLsn < m.terminalLsn)

def Attributable (b : EvidenceBundle) : Prop :=
  (∀ ev ∈ survivingSrcDedup b, ev.correlationKey.isSome = true) ∧
  (∀ ev ∈ divergentClientAckDedup b, ev.correlationKey.isSome = true) ∧
  (∀ sc ∈ sinkCommitsDedup b, sc.correlationKey.isSome = true) ∧
  allNoDup ((survivingSrcDedup b).filterMap (fun ev => ev.correlationKey)) = true

def insertNatPair (x : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [x]
  | y :: ys => if x.1 < y.1 then x :: y :: ys else y :: insertNatPair x ys

def sortNatPairs : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | x :: xs => insertNatPair x (sortNatPairs xs)

def natAsciiBytesAux : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    let d := UInt8.ofNat (48 + n % 10)
    if n < 10 then d :: acc
    else natAsciiBytesAux fuel (n / 10) (d :: acc)

def natAsciiBytes (n : Nat) : List UInt8 :=
  natAsciiBytesAux (n + 1) n []

def joinBytesSep (sep : List UInt8) : List (List UInt8) → List UInt8
  | [] => []
  | [x] => x
  | x :: xs => x ++ sep ++ joinBytesSep sep xs

def terminalOffsetsJsonBytes (pairs : List (Nat × Nat)) : List UInt8 :=
  let elems := pairs.map fun (p, o) =>
    [0x5b] ++ natAsciiBytes p ++ [0x2c] ++ natAsciiBytes o ++ [0x5d]
  [0x5b] ++ joinBytesSep [0x2c] elems ++ [0x5d]

def matchingPartitionSeals (b : EvidenceBundle) : List PartitionTerminalReceipt :=
  b.partitionSet.filterMap (fun p =>
    b.kafkaPartitionSeals.find? (fun r => r.runId == b.runId && r.partition == p))

/-- Canonical SHA-256 of `[[partition, terminalOffset], ...]` sorted by `partition`
    matching `reconciler.py:terminal_offsets_digest`. -/
def expectedTerminalOffsetsDigest (b : EvidenceBundle) : String :=
  let pairs := sortNatPairs ((matchingPartitionSeals b).map fun r => (r.partition, r.terminalOffset))
  sha256Bytes (terminalOffsetsJsonBytes pairs)

/-- Run-bound 4-link terminal receipt chain:
    1. Source capture complete + same-run `sourceTerminalMarker` with `terminalLsn > 0`.
    2. Every partition `p ∈ partitionSet` has same-run acked Kafka terminal receipt matching `terminalLsn`.
    3. Same-run `sinkBarrier` whose `terminalOffsetsDigest` equals the canonical SHA-256
       `expectedTerminalOffsetsDigest b`, `barrierCommitLsn > 0`, every sink commit has `sinkCommitLsn < barrierCommitLsn`,
       and every partition's consumer offset is `≥ terminalNextOffset`.
    4. Sink capture complete + same-run `sinkWalDrain` with `drainedLsn ≥ barrierCommitLsn` + every sink commit has `sinkCommitLsn ≤ drainedLsn`. -/
def isSealedBool (b : EvidenceBundle) : Bool :=
  if !b.ancestryValid || !b.sourceCaptureComplete || !b.sinkCaptureComplete || b.partitionSet.isEmpty then
    false
  else
    match b.sourceTerminalMarker, b.sinkBarrier, b.sinkWalDrain with
    | some m, some sb, some sw =>
      m.runId == b.runId &&
      m.markerSeq > 0 &&
      m.terminalLsn > 0 &&
      sb.runId == b.runId &&
      sb.terminalOffsetsDigest == expectedTerminalOffsetsDigest b &&
      sb.barrierCommitLsn > 0 &&
      sw.runId == b.runId &&
      sw.drainedLsn ≥ sb.barrierCommitLsn &&
      b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn < sb.barrierCommitLsn) &&
      b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn ≤ sw.drainedLsn) &&
      b.partitionSet.all (fun p =>
        match b.kafkaPartitionSeals.find? (fun r =>
          r.runId == b.runId && r.partition == p &&
          r.sourceTerminalLsn == m.terminalLsn && r.producerAcked &&
          r.terminalNextOffset == r.terminalOffset + 1) with
        | some r =>
          sb.consumerOffsets.any (fun co =>
            co.partition == p && co.committedOffset ≥ r.terminalNextOffset)
        | none => false)
    | _, _, _ => false

def Sealed (b : EvidenceBundle) : Prop :=
  isSealedBool b = true

/-- Independent raw agreement over canonical surviving source events and
    `WalReceiptId`-deduped sink commits. -/
def RawAgreement (b : EvidenceBundle) : Prop :=
  divergentClientAckDedup b = [] ∧
  (∀ ev ∈ survivingSrcDedup b, ∃ k, ev.correlationKey = some k ∧
    ∃ sc, sinkCommitsForKey b k = [sc] ∧ sc.digest = ev.digest) ∧
  (∀ sc ∈ sinkCommitsDedup b, ∃ k, sc.correlationKey = some k ∧
    (survivingSrcForKey b k).length = 1 ∧ (sinkCommitsForKey b k).length = 1)

def WitnessHolds (b : EvidenceBundle) : ViolationWitness → Prop
  | .missingEffect k =>
    (survivingSrcForKey b k).length ≥ 1 ∧ sinkCommitsForKey b k = []
  | .duplicateEffect k =>
    (sinkCommitsForKey b k).length ≥ 2 ∧ (survivingSrcForKey b k).length ≤ 1
  | .digestMismatch k =>
    (survivingSrcForKey b k).length ≤ 1 ∧
    ∃ ev ∈ survivingSrcForKey b k, ∃ sc ∈ sinkCommitsForKey b k, sc.digest ≠ ev.digest
  | .orphanSinkEffect k =>
    (sinkCommitsForKey b k).length ≥ 1 ∧ survivingSrcForKey b k = []
  | .clientAckDivergence k =>
    ∃ ev ∈ divergentClientAckDedup b, ev.correlationKey = some k

/-- Reflexive admissible completions on valid sealed bundles; admits sink-delay
    when unsealed and source-lag extensions when `!sourceCaptureComplete`. -/
def AdmissibleCompletion (prefixB fullB : EvidenceBundle) : Prop :=
  ValidInput prefixB ∧
  ValidInput fullB ∧
  Sealed fullB ∧
  fullB.runId = prefixB.runId ∧
  fullB.systemId = prefixB.systemId ∧
  fullB.uniqueWorkloadKeys = prefixB.uniqueWorkloadKeys ∧
  (prefixB.partitionSet ≠ [] → fullB.partitionSet = prefixB.partitionSet) ∧
  (prefixB.ancestryValid = true →
    fullB.ancestryValid = true ∧
    fullB.forksList = prefixB.forksList ∧
    fullB.promotedTli = prefixB.promotedTli) ∧
  (∀ ev ∈ prefixB.sourceEvents, ev ∈ fullB.sourceEvents) ∧
  (∀ sc ∈ prefixB.sinkCommits, sc ∈ fullB.sinkCommits) ∧
  (prefixB.sourceCaptureComplete = true → prefixB.ancestryValid = true →
    fullB.sourceEvents = prefixB.sourceEvents) ∧
  (Sealed prefixB →
    fullB.sourceEvents = prefixB.sourceEvents ∧ fullB.sinkCommits = prefixB.sinkCommits) ∧
  (Attributable prefixB → prefixB.uniqueWorkloadKeys = true →
    ∀ k, (survivingSrcForKey fullB k).length ≤ 1)

structure SoundVerifier (v : EvidenceBundle → Verdict) : Prop where
  valid_not_invalid : ∀ b, ValidInput b → ∀ msg, v b ≠ .invalidInput msg
  agree_sound : ∀ b, v b = .agree →
    ValidInput b ∧ ∀ full, AdmissibleCompletion b full → RawAgreement full
  violation_sound : ∀ b ws, v b = .violation ws →
    ValidInput b ∧ ws ≠ [] ∧
    ∀ w ∈ ws, ∀ full, AdmissibleCompletion b full → WitnessHolds full w

end PgFailoverVerify
