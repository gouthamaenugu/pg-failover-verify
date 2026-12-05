/-
  PgFailoverVerify.NegativeFixtures
  Verified negative-control fixtures and machine-checked counterexamples ensuring:
  - INVALID_INPUT overrides VIOLATION (`corrupt + duplicate -> invalidInput`)
  - Conflicting pre-fork canonical payloads & cyclic forks -> `invalidInput`
  - Unsealed sink delay, prior-run offsets, paused producer, and partial partition seals -> `unknown`
  - Source lag never emits false `orphanSinkEffect`, and delayed completion agrees
  - Unattributable / colliding correlation keys -> `unknown` (even with matching sink rows)
  - Unsealed irreversible duplicates (`uniqueWorkloadKeys`) still fail fast with `violation`
  - `clientAckDivergence` and `orphanSinkEffects` remain cleanly separated in `DivergenceReport`
  - Same `WalReceiptId` is idempotent while distinct `WalReceiptId`s for same payload trigger `duplicateEffect`
-/
import PgFailoverVerify.Spec
import PgFailoverVerify.Protocol
import PgFailoverVerify.Proofs

namespace PgFailoverVerify

section NegativeControls

/-- 1. Corrupt `systemId = ""` combined with a duplicate sink commit MUST yield `.invalidInput`
    (`INVALID_INPUT > VIOLATION`), never `.violation` or `.agree`. -/
def corruptPlusDuplicateBundle : EvidenceBundle :=
  { bGood_41_42 with
    systemId := ""
    sinkCommits := sinkBad_42_42 }

theorem corrupt_plus_duplicate_invalid :
    reconcile corruptPlusDuplicateBundle = .invalidInput "empty system_id" ∧
    reconcile corruptPlusDuplicateBundle ≠ .agree ∧
    (∀ ws, reconcile corruptPlusDuplicateBundle ≠ .violation ws) :=
  ⟨rfl, (fun h => by cases h), (fun _ h => by cases h)⟩

/-- 2. Pre-fork conflict (`t2=2` forked from `t1=1` at `forkLsn=100`, LSN 80 payload mismatch)
    MUST yield `.invalidInput`, rejecting corrupt fork history. -/
def conflictingPreForkBundle : EvidenceBundle :=
  { bGood_41_42 with
    sourceEvents := [
      ev41,
      { systemId := sysSrc41, branchTli := 2, commitLsn := 80, ordinal := 0
        correlationKey := some 41, digest := "order:41:tampered", clientAcked := true },
      ev42
    ] }

theorem conflicting_prefork_payload_invalid :
    reconcile conflictingPreForkBundle =
      .invalidInput "fork prefix conflict: diverging payloads at identical canonical pre-fork coordinate" ∧
    reconcile conflictingPreForkBundle ≠ .agree :=
  ⟨rfl, by intro h; cases h⟩

/-- 3. Cyclic / non-increasing fork ancestry (`parentTimeline ≥ timeline`) MUST yield `.invalidInput`. -/
def cyclicForkBundle : EvidenceBundle :=
  { bGood_41_42 with
    forksList := [{ timeline := 2, parentTimeline := 2, forkLsn := 100 }] }

theorem cyclic_fork_invalid :
    reconcile cyclicForkBundle = .invalidInput "invalid or cyclic fork ancestry entry" ∧
    reconcile cyclicForkBundle ≠ .agree :=
  ⟨rfl, by intro h; cases h⟩

/-- 4. Sink-delay prefix (`unsealedPrefix_41`) MUST yield `.unknown` (never `.agree` or `.violation`). -/
theorem unsealed_sink_delay_unknown :
    reconcile unsealedPrefix_41 =
      .unknown [.missingKafkaPartitionSeal 0, .missingSinkBarrier, .missingSinkCapture, .sinkDrainLag] ∧
    reconcile unsealedPrefix_41 ≠ .agree ∧
    (∀ ws, reconcile unsealedPrefix_41 ≠ .violation ws) :=
  ⟨rfl, (fun h => by cases h), (fun _ h => by cases h)⟩

/-- 5. Terminal receipts bound to `"run-0"` CANNOT seal `"run-1"` even if offsets/digests look complete. -/
def priorRunOffsetsBundle : EvidenceBundle :=
  let base := mkSealedBundle41 "run-0" [ev41] [sink41_r1]
  { base with runId := "run-1" }

theorem prior_run_offsets_cannot_seal :
    reconcile priorRunOffsetsBundle =
      .unknown [.missingSourceTerminalMarker, .missingKafkaPartitionSeal 0, .missingSinkBarrier, .sinkDrainLag] ∧
    reconcile priorRunOffsetsBundle ≠ .agree ∧
    (∀ ws, reconcile priorRunOffsetsBundle ≠ .violation ws) :=
  ⟨rfl, (fun h => by cases h), (fun _ h => by cases h)⟩

/-- 6. Paused producer before terminal marker emission for `"run-1"` (with sink drain present,
    missing same-run source terminal marker & Kafka seal) MUST yield `.unknown`. -/
def pausedProducerBundle : EvidenceBundle :=
  { runId := "run-1"
    systemId := sysSrc41
    promotedTli := 2
    forksList := forks41
    sourceEvents := [ev41]
    sinkCommits := [sink41_r1]
    sourceCaptureComplete := true
    sinkCaptureComplete := true
    ancestryValid := true
    uniqueWorkloadKeys := true
    partitionSet := [0]
    sourceTerminalMarker := none
    kafkaPartitionSeals := [{
      runId := "run-0", partition := 0, sourceTerminalLsn := 100
      terminalOffset := 10, terminalNextOffset := 11, producerAcked := true
    }]
    sinkBarrier := some {
      runId := "run-1", terminalOffsetsDigest := "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945"
      barrierCommitLsn := 250
      consumerOffsets := [{ partition := 0, committedOffset := 11 }]
    }
    sinkWalDrain := some { runId := "run-1", drainedLsn := 250 } }

theorem paused_producer_cannot_seal :
    reconcile pausedProducerBundle =
      .unknown [.missingSourceTerminalMarker, .missingKafkaPartitionSeal 0] ∧
    reconcile pausedProducerBundle ≠ .agree := by
  have hFalse : (("run-0" == "run-1") && (0 == 0)) = false := rfl
  have h : reconcile pausedProducerBundle =
      .unknown [.missingSourceTerminalMarker, .missingKafkaPartitionSeal 0] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [pausedProducerBundle]
    simp only [expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, hFalse, List.map,
      sortNatPairs, sha256_empty_list_val]
    rfl
  exact ⟨h, (fun hEq => by rw [h] at hEq; cases hEq)⟩

/-- 7. Multi-partition seal missing partition `1` (partition `0` sealed) MUST yield `.unknown`. -/
def partialPartitionSealBundle : EvidenceBundle :=
  { bGood_41_42 with partitionSet := [0, 1] }

theorem partial_partition_seal_unknown :
    reconcile partialPartitionSealBundle =
      .unknown [.missingKafkaPartitionSeal 1] ∧
    reconcile partialPartitionSealBundle ≠ .agree := by
  have h01 : (0 == 1) = false := rfl
  have hRec : reconcile partialPartitionSealBundle =
      .unknown [.missingKafkaPartitionSeal 1] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [partialPartitionSealBundle, bGood_41_42, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, beq_self_eq_true,
      Bool.true_and, h01, List.map, sortNatPairs, insertNatPair, sha256_0_10_val]
    rfl
  exact ⟨hRec, (fun h => by rw [hRec] at h; cases h)⟩

/-- 8. Source capture lag (`!sourceCaptureComplete`) with committed sink `[sink41_r1]` MUST return
    `.unknown` and MUST NOT emit a false `orphanSinkEffect`; sealed completion agrees. -/
def sourceLagPrefixBundle : EvidenceBundle :=
  { runId := "run-src-lag"
    systemId := sysSrc41
    promotedTli := 2
    forksList := forks41
    sourceEvents := []
    sinkCommits := [sink41_r1]
    sourceCaptureComplete := false
    sinkCaptureComplete := true
    ancestryValid := true
    uniqueWorkloadKeys := true
    partitionSet := [0]
    sourceTerminalMarker := none
    kafkaPartitionSeals := []
    sinkBarrier := none
    sinkWalDrain := some { runId := "run-src-lag", drainedLsn := 250 } }

def sourceLagCompletedBundle : EvidenceBundle :=
  mkSealedBundle41 "run-src-lag" [ev41] [sink41_r1]

theorem source_lag_prefix_no_false_orphan :
    reconcile sourceLagPrefixBundle =
      .unknown [.missingSourceCapture, .missingSourceTerminalMarker,
        .missingKafkaPartitionSeal 0, .missingSinkBarrier, .sinkDrainLag] ∧
    (∀ ws, reconcile sourceLagPrefixBundle ≠ .violation ws) ∧
    reconcile sourceLagCompletedBundle = .agree := by
  have hLag : reconcile sourceLagPrefixBundle =
      .unknown [.missingSourceCapture, .missingSourceTerminalMarker,
        .missingKafkaPartitionSeal 0, .missingSinkBarrier, .sinkDrainLag] := rfl
  have hDone : reconcile sourceLagCompletedBundle = .agree := by
    unfold reconcile collectViolations collectMissingWitnesses
    dsimp only [sourceLagCompletedBundle, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hLag, (fun _ h => by cases h), hDone⟩

/-- 9a. Ambiguous source correlation keys (`ev42` and a second canonical event BOTH with key `42`)
    MUST yield `.unknown [.unattributable]`, even when sink commits have matching count/payloads. -/
def ev42Colliding : SourceEvent :=
  { systemId := sysSrc41, branchTli := 2, commitLsn := 125, ordinal := 0
    correlationKey := some 42, digest := "order:42:paid", clientAcked := true }

def ambiguousCollidingKeyBundle : EvidenceBundle :=
  mkSealedBundle41 "run-ambig-42" [ev42, ev42Colliding] [sink42_r1, sink42_r2]

theorem unattributable_ambiguous_unknown :
    reconcile ambiguousCollidingKeyBundle = .unknown [.unattributable] ∧
    reconcile ambiguousCollidingKeyBundle ≠ .agree ∧
    (∀ ws, reconcile ambiguousCollidingKeyBundle ≠ .violation ws) := by
  have hRec : reconcile ambiguousCollidingKeyBundle = .unknown [.unattributable] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [ambiguousCollidingKeyBundle, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hRec, (fun h => by rw [hRec] at h; cases h), (fun _ h => by rw [hRec] at h; cases h)⟩

/-- 9b. Missing `correlationKey = none` renders bundle unattributable -> `.unknown`. -/
def missingCorrelationKeyBundle : EvidenceBundle :=
  mkSealedBundle41 "run-none-key"
    [{ ev41 with correlationKey := none }]
    [{ sink41_r1 with correlationKey := none }]

theorem unattributable_missing_key_unknown :
    reconcile missingCorrelationKeyBundle = .unknown [.unattributable] ∧
    reconcile missingCorrelationKeyBundle ≠ .agree := by
  have hRec : reconcile missingCorrelationKeyBundle = .unknown [.unattributable] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [missingCorrelationKeyBundle, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hRec, (fun h => by rw [hRec] at h; cases h)⟩

/-- 10. Irreversible duplicate under `!sinkCaptureComplete` when `uniqueWorkloadKeys = true`
    still fails fast with `.violation [.duplicateEffect 42]`. -/
def unsealedDuplicateBundle : EvidenceBundle :=
  { runId := "run-unsealed-dup"
    systemId := sysSrc41
    promotedTli := 2
    forksList := forks41
    sourceEvents := [ev42]
    sinkCommits := [sink42_r1, sink42_r2]
    sourceCaptureComplete := true
    sinkCaptureComplete := false
    ancestryValid := true
    uniqueWorkloadKeys := true
    partitionSet := [0]
    sourceTerminalMarker := some { runId := "run-unsealed-dup", markerSeq := 1, terminalLsn := 150 }
    kafkaPartitionSeals := []
    sinkBarrier := none
    sinkWalDrain := none }

theorem unsealed_irreversible_duplicate_violation :
    reconcile unsealedDuplicateBundle = .violation [.duplicateEffect 42] :=
  rfl

/-- 11. Client-ack divergence (client acked on abandoned old timeline `tli=1, lsn=150 > forkLsn 100`)
    is reported separately from `orphanSinkEffects` in BOTH `reconcile` and `DivergenceReport`. -/
def evDivergent43 : SourceEvent :=
  { systemId := sysSrc41, branchTli := 1, commitLsn := 150, ordinal := 0
    correlationKey := some 43, digest := "order:43:abandoned", clientAcked := true }

def sinkOrphan99 : SinkCommit :=
  { receiptId := { sinkSystemId := sysSink41, sinkTimeline := 1, sinkCommitLsn := 230, ordinal := 0 }
    correlationKey := some 99, digest := "order:99:orphan" }

def divergenceAndOrphanBundle : EvidenceBundle :=
  mkSealedBundle41 "run-div-orphan" [ev41, evDivergent43] [sink41_r1, sinkOrphan99]

theorem client_ack_divergence_vs_orphan_distinct :
    reconcile divergenceAndOrphanBundle =
      .violation [.orphanSinkEffect 99, .clientAckDivergence 43] ∧
    computeDivergenceReport divergenceAndOrphanBundle =
      { survivingAgree := false
        clientAckDivergence := [43]
        orphanSinkEffects := [99]
        missingSurvivingEffects := []
        duplicateSinkEffects := []
        digestMismatches := [] } := by
  have hRec : reconcile divergenceAndOrphanBundle =
      .violation [.orphanSinkEffect 99, .clientAckDivergence 43] := by
    unfold reconcile collectViolations collectMissingWitnesses
    dsimp only [divergenceAndOrphanBundle, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hRec, rfl⟩

/-- 12. Identical `WalReceiptId` re-delivery dedups idempotently to `.agree`,
    whereas two distinct `WalReceiptId`s for the same `(key, digest)` are `.duplicateEffect`. -/
def idempotentSameReceiptBundle : EvidenceBundle :=
  mkSealedBundle41 "run-idemp" [ev41] [sink41_r1, sink41_r1]

def twoDistinctReceiptsSamePayloadBundle : EvidenceBundle :=
  mkSealedBundle41 "run-dup-distinct" [ev42] [sink42_r1, sink42_r2]

theorem same_receipt_id_idempotent_agree :
    reconcile idempotentSameReceiptBundle = .agree := by
  unfold reconcile collectViolations collectMissingWitnesses
  dsimp only [idempotentSameReceiptBundle, mkSealedBundle41]
  simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
    List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
    sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
  rfl

theorem two_distinct_receipts_same_payload_duplicate :
    reconcile twoDistinctReceiptsSamePayloadBundle = .violation [.duplicateEffect 42] := by
  unfold reconcile collectViolations collectMissingWitnesses
  dsimp only [twoDistinctReceiptsSamePayloadBundle, mkSealedBundle41]
  simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
    List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
    sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
  rfl

/-- 13. Tampered `sinkBarrier.terminalOffsetsDigest := "wrong"` MUST break `Sealed`
    and return `.unknown [.missingSinkBarrier]` (never `.agree`). -/
def tamperedBarrierDigestBundle : EvidenceBundle :=
  { bGood_41_42 with
    sinkBarrier := some {
      runId := "run-41-42", terminalOffsetsDigest := "wrong"
      barrierCommitLsn := 300
      consumerOffsets := [{ partition := 0, committedOffset := 11 }]
    } }

theorem tampered_barrier_digest_unknown :
    isSealedBool tamperedBarrierDigestBundle = false ∧
    reconcile tamperedBarrierDigestBundle = .unknown [.missingSinkBarrier] ∧
    reconcile tamperedBarrierDigestBundle ≠ .agree := by
  have hSeal : isSealedBool tamperedBarrierDigestBundle = false := by
    unfold isSealedBool expectedTerminalOffsetsDigest matchingPartitionSeals
    dsimp only [tamperedBarrierDigestBundle, bGood_41_42, mkSealedBundle41]
    simp only [List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  have hRec : reconcile tamperedBarrierDigestBundle = .unknown [.missingSinkBarrier] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [tamperedBarrierDigestBundle, bGood_41_42, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hSeal, hRec, (fun h => by rw [hRec] at h; cases h)⟩

/-- 14. A sink commit at LSN `400` beyond `barrierCommitLsn = 300` and `sinkWalDrainLsn = 300`
    MUST break `Sealed` and return `.unknown [.missingSinkBarrier, .sinkDrainLag]` (never `.agree`). -/
def sinkBeyondBarrierBundle : EvidenceBundle :=
  mkSealedBundle41 "run-41-42" src_41_42 [
    sink41_r1,
    { receiptId := { sinkSystemId := sysSink41, sinkTimeline := 1, sinkCommitLsn := 400, ordinal := 0 }
      correlationKey := some 42, digest := "order:42:paid" }
  ]

theorem sink_beyond_barrier_drain_unknown :
    isSealedBool sinkBeyondBarrierBundle = false ∧
    reconcile sinkBeyondBarrierBundle = .unknown [.missingSinkBarrier, .sinkDrainLag] ∧
    reconcile sinkBeyondBarrierBundle ≠ .agree := by
  have hSeal : isSealedBool sinkBeyondBarrierBundle = false := by
    unfold isSealedBool expectedTerminalOffsetsDigest matchingPartitionSeals
    dsimp only [sinkBeyondBarrierBundle, mkSealedBundle41]
    simp only [List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  have hRec : reconcile sinkBeyondBarrierBundle = .unknown [.missingSinkBarrier, .sinkDrainLag] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [sinkBeyondBarrierBundle, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hSeal, hRec, (fun h => by rw [hRec] at h; cases h)⟩

/-- 15. A surviving source event at or beyond `sourceTerminalMarker.terminalLsn` (`150 ≥ 150`)
    MUST fail `ValidInput` with `.invalidInput`. -/
def sourceAtTerminalBundle : EvidenceBundle :=
  mkSealedBundle41 "run-41-42" [ev41, { ev42 with commitLsn := 150 }] sinkGood_41_42

theorem source_at_or_beyond_terminal_invalid :
    reconcile sourceAtTerminalBundle =
      .invalidInput "source effect is at or beyond its terminal marker" :=
  rfl

/-- 16. A `sinkWalDrain` receipt bound to `"previous-run"` CANNOT seal `runId = "run-41-42"`,
    breaking `Sealed` and returning `.unknown [.sinkDrainLag]` (never `.agree`). -/
def sinkWalPriorRunBundle : EvidenceBundle :=
  { bGood_41_42 with
    sinkWalDrain := some { runId := "previous-run", drainedLsn := 300 } }

theorem sink_wal_prior_run_unknown :
    isSealedBool sinkWalPriorRunBundle = false ∧
    reconcile sinkWalPriorRunBundle = .unknown [.sinkDrainLag] ∧
    reconcile sinkWalPriorRunBundle ≠ .agree := by
  have hSeal : isSealedBool sinkWalPriorRunBundle = false := by
    unfold isSealedBool expectedTerminalOffsetsDigest matchingPartitionSeals
    dsimp only [sinkWalPriorRunBundle, bGood_41_42, mkSealedBundle41]
    simp only [List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  have hRec : reconcile sinkWalPriorRunBundle = .unknown [.sinkDrainLag] := by
    unfold reconcile collectUnknownReasons collectSealUnknownReasons collectViolations collectMissingWitnesses
    dsimp only [sinkWalPriorRunBundle, bGood_41_42, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  exact ⟨hSeal, hRec, (fun h => by rw [hRec] at h; cases h)⟩

end NegativeControls

end PgFailoverVerify
