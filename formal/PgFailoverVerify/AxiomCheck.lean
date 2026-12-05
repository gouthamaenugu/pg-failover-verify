/-
  PgFailoverVerify.AxiomCheck
  Prints `#print axioms` for every PLAN-S1 Section 1.1 theorem and negative-control theorem,
  and programmatically fails elaboration (exit ≠ 0) if any theorem is missing or uses an
  axiom outside `{propext, Quot.sound, Classical.choice}` (including `sorryAx`).
-/
import Lean
import PgFailoverVerify.Proofs
import PgFailoverVerify.NegativeFixtures

open PgFailoverVerify

#print axioms raw_lsn_non_unique_across_promotion
#print axioms common_prefix_replay_same_key
#print axioms timeline_scoped_key_injective
#print axioms observational_indistinguishability_row_count
#print axioms unsealed_prefix_forces_unknown
#print axioms admissible_completion_refl_sealed
#print axioms admissible_completion_exists
#print axioms reconcile_violation_sound
#print axioms reconcile_agree_iff
#print axioms reconcile_sealed_mismatch_complete
#print axioms reconcile_unattributable_unknown
#print axioms reconcile_is_sound_verifier

#print axioms corrupt_plus_duplicate_invalid
#print axioms conflicting_prefork_payload_invalid
#print axioms cyclic_fork_invalid
#print axioms unsealed_sink_delay_unknown
#print axioms prior_run_offsets_cannot_seal
#print axioms paused_producer_cannot_seal
#print axioms partial_partition_seal_unknown
#print axioms source_lag_prefix_no_false_orphan
#print axioms unattributable_ambiguous_unknown
#print axioms unattributable_missing_key_unknown
#print axioms unsealed_irreversible_duplicate_violation
#print axioms client_ack_divergence_vs_orphan_distinct
#print axioms same_receipt_id_idempotent_agree
#print axioms two_distinct_receipts_same_payload_duplicate
#print axioms tampered_barrier_digest_unknown
#print axioms sink_beyond_barrier_drain_unknown
#print axioms source_at_or_beyond_terminal_invalid
#print axioms sink_wal_prior_run_unknown

section AutomatedAudit

open Lean Lean.Elab.Command in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [``propext, ``Quot.sound, ``Classical.choice]
  let required : List Name := [
    ``PgFailoverVerify.raw_lsn_non_unique_across_promotion,
    ``PgFailoverVerify.common_prefix_replay_same_key,
    ``PgFailoverVerify.timeline_scoped_key_injective,
    ``PgFailoverVerify.observational_indistinguishability_row_count,
    ``PgFailoverVerify.unsealed_prefix_forces_unknown,
    ``PgFailoverVerify.admissible_completion_refl_sealed,
    ``PgFailoverVerify.admissible_completion_exists,
    ``PgFailoverVerify.reconcile_violation_sound,
    ``PgFailoverVerify.reconcile_agree_iff,
    ``PgFailoverVerify.reconcile_sealed_mismatch_complete,
    ``PgFailoverVerify.reconcile_unattributable_unknown,
    ``PgFailoverVerify.reconcile_is_sound_verifier,
    ``PgFailoverVerify.corrupt_plus_duplicate_invalid,
    ``PgFailoverVerify.conflicting_prefork_payload_invalid,
    ``PgFailoverVerify.cyclic_fork_invalid,
    ``PgFailoverVerify.unsealed_sink_delay_unknown,
    ``PgFailoverVerify.prior_run_offsets_cannot_seal,
    ``PgFailoverVerify.paused_producer_cannot_seal,
    ``PgFailoverVerify.partial_partition_seal_unknown,
    ``PgFailoverVerify.source_lag_prefix_no_false_orphan,
    ``PgFailoverVerify.unattributable_ambiguous_unknown,
    ``PgFailoverVerify.unattributable_missing_key_unknown,
    ``PgFailoverVerify.unsealed_irreversible_duplicate_violation,
    ``PgFailoverVerify.client_ack_divergence_vs_orphan_distinct,
    ``PgFailoverVerify.same_receipt_id_idempotent_agree,
    ``PgFailoverVerify.two_distinct_receipts_same_payload_duplicate,
    ``PgFailoverVerify.tampered_barrier_digest_unknown,
    ``PgFailoverVerify.sink_beyond_barrier_drain_unknown,
    ``PgFailoverVerify.source_at_or_beyond_terminal_invalid,
    ``PgFailoverVerify.sink_wal_prior_run_unknown
  ]
  for thm in required do
    if !env.contains thm then
      throwError "missing required theorem: {thm}"
  let mut checkedCount := 0
  for (n, _) in env.constants.map₁.toList do
    if n.toString.contains "PgFailoverVerify" then
      let axioms ← liftCoreM (collectAxioms n)
      for ax in axioms do
        if !(allowed.contains ax) then
          throwError "unapproved axiom {ax} used by {n}"
      checkedCount := checkedCount + 1
  IO.println s!"AxiomCheck OK: audited {checkedCount} constants, {required.length} required theorems; axioms subset of [propext, Quot.sound, Classical.choice], 0 sorry."

end AutomatedAudit
