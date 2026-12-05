/-
  PgFailoverVerify.Proofs
  Machine-checked, non-vacuous proofs for all PLAN-S1 Section 1.1 theorems.
  Pure core Lean 4 (zero external dependencies, zero sorry).
-/
import PgFailoverVerify.Spec
import PgFailoverVerify.Protocol

namespace PgFailoverVerify

/-! ## LawfulBEq and List Helper Lemmas -/

section Helpers

theorem walReceiptId_beq_true {a b : WalReceiptId} : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

instance : LawfulBEq WalReceiptId where
  eq_of_beq h := walReceiptId_beq_true.mp h
  rfl := walReceiptId_beq_true.mpr rfl

theorem canonicalEventKey_beq_true {a b : CanonicalEventKey} : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩

instance : LawfulBEq CanonicalEventKey where
  eq_of_beq h := canonicalEventKey_beq_true.mp h
  rfl := canonicalEventKey_beq_true.mpr rfl

theorem forkEntry_beq_true {a b : ForkEntry} : (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨rfl, rfl⟩, rfl⟩

instance : LawfulBEq ForkEntry where
  eq_of_beq h := forkEntry_beq_true.mp h
  rfl := forkEntry_beq_true.mpr rfl

theorem partitionTerminalReceipt_beq_true {a b : PartitionTerminalReceipt} :
    (a == b) = true ↔ a = b := by
  cases a; cases b
  simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; cases h; exact ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩

instance : LawfulBEq PartitionTerminalReceipt where
  eq_of_beq h := partitionTerminalReceipt_beq_true.mp h
  rfl := partitionTerminalReceipt_beq_true.mpr rfl

private theorem violationWitness_ofPair_eq (w : ViolationWitness) :
    ViolationWitness.ofPair (w.tag, w.keyVal) = some w := by
  cases w <;> rfl

instance : LawfulBEq ViolationWitness where
  eq_of_beq {a b} h := by
    simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : ViolationWitness.ofPair (a.tag, a.keyVal) = ViolationWitness.ofPair (b.tag, b.keyVal) :=
      congrArg ViolationWitness.ofPair (Prod.ext h.1 h.2)
    rw [violationWitness_ofPair_eq, violationWitness_ofPair_eq] at hp
    exact Option.some.inj hp
  rfl {a} := by
    simp only [BEq.beq, Bool.and_eq_true, decide_true, and_self]

private theorem unknownReason_ofPair_eq (r : UnknownReason) :
    UnknownReason.ofPair r.pair = some r := by
  cases r <;> rfl

instance : LawfulBEq UnknownReason where
  eq_of_beq {a b} h := by
    simp only [BEq.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    have hp : UnknownReason.ofPair a.pair = UnknownReason.ofPair b.pair :=
      congrArg UnknownReason.ofPair (Prod.ext h.1 h.2)
    rw [unknownReason_ofPair_eq, unknownReason_ofPair_eq] at hp
    exact Option.some.inj hp
  rfl {a} := by
    simp only [BEq.beq, Bool.and_eq_true, decide_true, and_self]

theorem mem_dedupByGo {α κ : Type} [BEq κ] (keyFn : α → κ) :
    ∀ (seen : List κ) (xs : List α) {x : α},
      x ∈ dedupByGo keyFn seen xs → x ∈ xs := by
  intro seen xs
  induction xs generalizing seen with
  | nil =>
    intro x hx
    simp [dedupByGo] at hx
  | cons u us ih =>
    intro x hx
    simp only [dedupByGo] at hx
    split at hx
    · exact List.mem_cons_of_mem u (ih seen hx)
    · cases hx with
      | head => exact List.mem_cons_self
      | tail _ hmem => exact List.mem_cons_of_mem u (ih (keyFn u :: seen) hmem)

theorem mem_dedupBy {α κ : Type} [BEq κ] (keyFn : α → κ) {xs : List α} {x : α}
    (hx : x ∈ dedupBy keyFn xs) : x ∈ xs :=
  mem_dedupByGo keyFn [] xs hx

theorem mem_dedupByGo_of_mem {α κ : Type} [BEq κ] [LawfulBEq κ] (keyFn : α → κ) :
    ∀ (seen : List κ) (xs : List α) {y : α},
      y ∈ xs → seen.contains (keyFn y) = false →
      ∃ z ∈ dedupByGo keyFn seen xs, keyFn z = keyFn y := by
  intro seen xs
  induction xs generalizing seen with
  | nil =>
    intro y hy _
    cases hy
  | cons u us ih =>
    intro y hy hnot
    by_cases hseen : seen.contains (keyFn u) = true
    · simp only [dedupByGo, hseen, ↓reduceIte]
      cases hy with
      | head =>
        rw [hseen] at hnot
        cases hnot
      | tail _ hy' =>
        exact ih seen hy' hnot
    · have hseenF : seen.contains (keyFn u) = false := Bool.eq_false_iff.mpr hseen
      simp only [dedupByGo, hseenF, Bool.false_eq_true, ↓reduceIte]
      cases hy with
      | head =>
        exact ⟨u, List.mem_cons_self, rfl⟩
      | tail _ hy' =>
        by_cases heq : keyFn u = keyFn y
        · exact ⟨u, List.mem_cons_self, heq⟩
        · have hnotMem : keyFn y ∉ seen := fun hm =>
            by have := List.contains_iff_mem.mpr hm; rw [hnot] at this; cases this
          have hnotMem' : keyFn y ∉ keyFn u :: seen := by
            intro hm
            rw [List.mem_cons] at hm
            rcases hm with h | h
            · exact heq h.symm
            · exact hnotMem h
          have hnot' : (keyFn u :: seen).contains (keyFn y) = false :=
            Bool.eq_false_iff.mpr (fun hc => hnotMem' (List.contains_iff_mem.mp hc))
          rcases ih (keyFn u :: seen) hy' hnot' with ⟨z, hz, hkz⟩
          exact ⟨z, List.mem_cons_of_mem u hz, hkz⟩

theorem mem_dedupBy_of_mem {α κ : Type} [BEq κ] [LawfulBEq κ] (keyFn : α → κ)
    {xs : List α} {y : α} (hy : y ∈ xs) :
    ∃ z ∈ dedupBy keyFn xs, keyFn z = keyFn y :=
  mem_dedupByGo_of_mem keyFn [] xs hy (by simp)

theorem dedupByGo_not_seen {α κ : Type} [BEq κ] [LawfulBEq κ] (keyFn : α → κ) :
    ∀ (seen : List κ) (xs : List α) {z : α},
      z ∈ dedupByGo keyFn seen xs → seen.contains (keyFn z) = false := by
  intro seen xs
  induction xs generalizing seen with
  | nil =>
    intro z hz
    simp [dedupByGo] at hz
  | cons u us ih =>
    intro z hz
    by_cases hseen : seen.contains (keyFn u) = true
    · simp only [dedupByGo, hseen, ↓reduceIte] at hz
      exact ih seen hz
    · have hseenF : seen.contains (keyFn u) = false := Bool.eq_false_iff.mpr hseen
      simp only [dedupByGo, hseenF, Bool.false_eq_true, ↓reduceIte] at hz
      cases hz with
      | head =>
        exact hseenF
      | tail _ hmem =>
        have hsub := ih (keyFn u :: seen) hmem
        have hNotMem : keyFn z ∉ keyFn u :: seen := fun hm => by
          have := List.contains_iff_mem.mpr hm
          rw [hsub] at this; cases this
        exact Bool.eq_false_iff.mpr (fun hc =>
          hNotMem (List.mem_cons_of_mem _ (List.contains_iff_mem.mp hc)))

theorem dedupByGo_filter_ge_two {α κ : Type} [BEq κ] [LawfulBEq κ] (keyFn : α → κ)
    (p : α → Bool) :
    ∀ (seen : List κ) (xs : List α),
      ((dedupByGo keyFn seen xs).filter p).length ≥ 2 →
      ∃ s1 ∈ dedupByGo keyFn seen xs, ∃ s2 ∈ dedupByGo keyFn seen xs,
        p s1 = true ∧ p s2 = true ∧ keyFn s1 ≠ keyFn s2 := by
  intro seen xs
  induction xs generalizing seen with
  | nil =>
    intro hlen
    simp [dedupByGo] at hlen
  | cons u us ih =>
    intro hlen
    by_cases hseen : seen.contains (keyFn u) = true
    · simp only [dedupByGo, hseen, ↓reduceIte] at hlen ⊢
      exact ih seen hlen
    · have hseenF : seen.contains (keyFn u) = false := Bool.eq_false_iff.mpr hseen
      simp only [dedupByGo, hseenF, Bool.false_eq_true, ↓reduceIte] at hlen ⊢
      by_cases hpu : p u = true
      · have hpos : 0 < ((dedupByGo keyFn (keyFn u :: seen) us).filter p).length := by
          rw [List.filter, hpu, List.length_cons] at hlen
          exact Nat.lt_of_succ_lt_succ hlen
        rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hpos) with ⟨s2, hs2⟩
        rw [List.mem_filter] at hs2
        have hns := dedupByGo_not_seen keyFn (keyFn u :: seen) us hs2.1
        have hNotMem : keyFn s2 ∉ (keyFn u :: seen) := fun hc => by
          have := List.contains_iff_mem.mpr hc
          rw [hns] at this; cases this
        have hne : keyFn u ≠ keyFn s2 := fun heq => hNotMem (by rw [heq]; exact List.mem_cons_self)
        exact ⟨u, List.mem_cons_self, s2, List.mem_cons_of_mem u hs2.1, hpu, hs2.2, hne⟩
      · have hpuF : p u = false := Bool.eq_false_iff.mpr hpu
        have hlen' : ((dedupByGo keyFn (keyFn u :: seen) us).filter p).length ≥ 2 := by
          simpa [List.filter, hpuF] using hlen
        rcases ih (keyFn u :: seen) hlen' with ⟨s1, hs1, s2, hs2, hp1, hp2, hne⟩
        exact ⟨s1, List.mem_cons_of_mem u hs1, s2, List.mem_cons_of_mem u hs2, hp1, hp2, hne⟩

theorem filter_filterMap_length_le_one_of_allNoDup {α β : Type} [BEq β] [LawfulBEq β]
    (f : α → Option β) :
    ∀ (xs : List α) (k : β),
      allNoDup (xs.filterMap f) = true →
      (xs.filter (fun x => f x == some k)).length ≤ 1 := by
  intro xs k hnd
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases hfx : f x with
    | none =>
      have hnd' : allNoDup (xs.filterMap f) = true := by
        simpa [List.filterMap, hfx] using hnd
      have ih' := ih hnd'
      simpa [List.filter, hfx] using ih'
    | some b =>
      have hnd_cons : allNoDup (b :: xs.filterMap f) = true := by
        simpa [List.filterMap, hfx] using hnd
      simp only [allNoDup, Bool.and_eq_true, Bool.not_eq_true'] at hnd_cons
      rcases hnd_cons with ⟨hnot, hnd'⟩
      have ih' := ih hnd'
      by_cases hbk : b = k
      · subst hbk
        have hzero : (xs.filter (fun y => f y == some b)).length = 0 := by
          have hnil : xs.filter (fun y => f y == some b) = [] := by
            rw [List.eq_nil_iff_forall_not_mem]
            intro y hy
            rw [List.mem_filter] at hy
            have hfy : f y = some b := by simpa using hy.2
            have hmem : b ∈ xs.filterMap f := List.mem_filterMap.mpr ⟨y, hy.1, hfy⟩
            have hcont : (xs.filterMap f).contains b = true := List.contains_iff_mem.mpr hmem
            rw [hnot] at hcont
            cases hcont
          simp [hnil]
        simp [List.filter, hfx, hzero]
      · have hne : (some b == some k) = false := by simp [hbk]
        simp [List.filter, hfx, hne, ih']

theorem mem_filter_length_ge_two_of_ne {α : Type} {xs : List α} {p : α → Bool}
    {a b : α} (ha : a ∈ xs) (hpa : p a = true) (hb : b ∈ xs) (hpb : p b = true) (hne : a ≠ b) :
    (xs.filter p).length ≥ 2 := by
  have ha' : a ∈ xs.filter p := List.mem_filter.mpr ⟨ha, hpa⟩
  have hb' : b ∈ xs.filter p := List.mem_filter.mpr ⟨hb, hpb⟩
  cases hflt : xs.filter p with
  | nil =>
    rw [hflt] at ha'; cases ha'
  | cons u us =>
    rw [hflt] at ha' hb'
    cases us with
    | nil =>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
      exact False.elim (hne (ha'.trans hb'.symm))
    | cons v vs =>
      simp

theorem mem_insertOrd_iff {α : Type} [Ord α] {x a : α} {xs : List α} :
    a ∈ insertOrd x xs ↔ a = x ∨ a ∈ xs := by
  induction xs with
  | nil => simp [insertOrd]
  | cons y ys ih =>
    simp only [insertOrd]
    split
    · simp [List.mem_cons]
    · simp only [List.mem_cons, ih]
      constructor
      · rintro (rfl | rfl | h) <;> simp_all
      · rintro (rfl | rfl | h) <;> simp_all

theorem mem_sortByOrd_iff {α : Type} [Ord α] {xs : List α} {x : α} :
    x ∈ sortByOrd xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [sortByOrd]
  | cons y ys ih =>
    simp only [sortByOrd, mem_insertOrd_iff, ih, List.mem_cons]

theorem mem_sortAndDedup_iff {α : Type} [Ord α] [BEq α] [LawfulBEq α]
    {xs : List α} {x : α} :
    x ∈ sortAndDedup xs ↔ x ∈ xs := by
  constructor
  · intro hx
    have hx1 : x ∈ sortByOrd xs := mem_dedupBy id hx
    exact mem_sortByOrd_iff.mp hx1
  · intro hx
    have hx1 : x ∈ sortByOrd xs := mem_sortByOrd_iff.mpr hx
    rcases mem_dedupBy_of_mem id hx1 with ⟨z, hz, hzx⟩
    have hzx' : z = x := hzx
    subst hzx'
    exact hz

theorem sortAndDedup_ne_nil {α : Type} [Ord α] [BEq α] [LawfulBEq α]
    {xs : List α} (hne : xs ≠ []) : sortAndDedup xs ≠ [] := by
  intro heq
  rcases List.exists_mem_of_ne_nil xs hne with ⟨x, hx⟩
  have hx' : x ∈ sortAndDedup xs := mem_sortAndDedup_iff.mpr hx
  rw [heq] at hx'
  cases hx'

end Helpers

/-! ## Section 1: Shared-Prefix Physical WAL Consistency & Canonical Timeline Theorems -/

section PhysicalWalTheorems

theorem origin_record_exists (wal : PhysicalWal)
    (hSys : ∀ r ∈ wal.records, r.systemId = wal.systemId)
    (hAcyc : ForkAcyclic wal.forks)
    (hPrefix : ForkPrefixConsistent wal) :
    ∀ fuel (r : PhysicalWalRecord), r ∈ wal.records → r.branchTli ≤ fuel →
      ∃ o ∈ wal.records,
        o.branchTli = originTimelineAux fuel wal.forks r.branchTli r.commitLsn ∧
        o.commitLsn = r.commitLsn ∧
        o.ordinal = r.ordinal ∧
        o.change = r.change ∧
        o.systemId = r.systemId ∧
        IsOriginRecord wal.forks o := by
  intro fuel
  induction fuel with
  | zero =>
    intro r hr hle
    have ht0 : r.branchTli = 0 := Nat.eq_zero_of_le_zero hle
    have hnone : wal.forks r.branchTli = none := by
      cases hfk : wal.forks r.branchTli with
      | none => rfl
      | some pf =>
        have hlt := hAcyc r.branchTli pf.1 pf.2 hfk
        rw [ht0] at hlt
        exact False.elim (Nat.not_lt_zero _ hlt)
    refine ⟨r, hr, ?_, rfl, rfl, rfl, rfl, ?_⟩
    · simp [originTimelineAux]
    · intro p f hfk
      rw [hnone] at hfk
      cases hfk
  | succ n ih =>
    intro r hr hle
    cases hfk : wal.forks r.branchTli with
    | none =>
      refine ⟨r, hr, ?_, rfl, rfl, rfl, rfl, ?_⟩
      · simp [originTimelineAux, hfk]
      · intro p f hfk'
        rw [hfk] at hfk'
        cases hfk'
    | some pf =>
      rcases pf with ⟨parent, forkLsn⟩
      by_cases hpre : r.commitLsn ≤ forkLsn
      · rcases hPrefix r.branchTli parent forkLsn hfk r hr rfl hpre with
          ⟨r1, hr1, ht1, hlsn1, hord1, hchg1⟩
        have hlt : parent < r.branchTli := hAcyc r.branchTli parent forkLsn hfk
        have hle1 : r1.branchTli ≤ n := by
          rw [ht1]
          exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hlt hle)
        rcases ih r1 hr1 hle1 with ⟨o, hoMem, hoTli, hoLsn, hoOrd, hoChg, _, hoOrig⟩
        refine ⟨o, hoMem, ?_, hoLsn.trans hlsn1, hoOrd.trans hord1, hoChg.trans hchg1, ?_, hoOrig⟩
        · simp only [originTimelineAux, hfk, hpre, ↓reduceIte]
          rw [← ht1, ← hlsn1]
          exact hoTli
        · exact (hSys o hoMem).trans (hSys r hr).symm
      · have hgt : forkLsn < r.commitLsn := Nat.lt_of_not_le hpre
        refine ⟨r, hr, ?_, rfl, rfl, rfl, rfl, ?_⟩
        · simp [originTimelineAux, hfk, hpre]
        · intro p f hfk'
          rw [hfk] at hfk'
          cases hfk'
          exact hgt

/-- Common-prefix replay theorem: two physical WAL observations of the same
    independent `LogicalChange` (even decoded across primary and promoted standby
    connections) map to the identical canonical `(systemId, originTimeline, commitLsn, ordinal)` key. -/
theorem common_prefix_replay_same_key (wal : PhysicalWal)
    (hValid : ValidPhysicalWal wal)
    (r1 r2 : PhysicalWalRecord) (hr1 : r1 ∈ wal.records) (hr2 : r2 ∈ wal.records)
    (hSameId : r1.change.changeId = r2.change.changeId) :
    canonicalKeyOfRecord wal.forks r1 = canonicalKeyOfRecord wal.forks r2 := by
  rcases hValid with ⟨hSys, hAcyc, _, hPrefix, hOrig⟩
  rcases origin_record_exists wal hSys hAcyc hPrefix r1.branchTli r1 hr1 (Nat.le_refl _) with
    ⟨o1, ho1Mem, ho1Tli, ho1Lsn, ho1Ord, ho1Chg, _, ho1Orig⟩
  rcases origin_record_exists wal hSys hAcyc hPrefix r2.branchTli r2 hr2 (Nat.le_refl _) with
    ⟨o2, ho2Mem, ho2Tli, ho2Lsn, ho2Ord, ho2Chg, _, ho2Orig⟩
  have hOrigId : o1.change.changeId = o2.change.changeId := by
    rw [ho1Chg, ho2Chg]
    exact hSameId
  rcases hOrig o1 ho1Mem o2 ho2Mem ho1Orig ho2Orig hOrigId with ⟨hTli, hLsn, hOrd⟩
  have hSysEq : r1.systemId = r2.systemId := (hSys r1 hr1).trans (hSys r2 hr2).symm
  have hOriginEq : originTimeline wal.forks r1.branchTli r1.commitLsn =
      originTimeline wal.forks r2.branchTli r2.commitLsn := by
    unfold originTimeline
    rw [← ho1Tli, ← ho2Tli, hTli]
  have hCommitEq : r1.commitLsn = r2.commitLsn := ho1Lsn.symm.trans (hLsn.trans ho2Lsn)
  have hOrdEq : r1.ordinal = r2.ordinal := ho1Ord.symm.trans (hOrd.trans ho2Ord)
  show CanonicalEventKey.mk r1.systemId (originTimeline wal.forks r1.branchTli r1.commitLsn)
      r1.commitLsn r1.ordinal =
    CanonicalEventKey.mk r2.systemId (originTimeline wal.forks r2.branchTli r2.commitLsn)
      r2.commitLsn r2.ordinal
  rw [hSysEq, hOriginEq, hCommitEq, hOrdEq]

/-- Timeline-scoped key injectivity: equal canonical keys within a `ValidPhysicalWal`
    always denote the exact same `LogicalChange` (and distinct logical changes
    always receive distinct canonical keys). -/
theorem timeline_scoped_key_injective (wal : PhysicalWal)
    (hValid : ValidPhysicalWal wal)
    (r1 r2 : PhysicalWalRecord) (hr1 : r1 ∈ wal.records) (hr2 : r2 ∈ wal.records)
    (hKey : canonicalKeyOfRecord wal.forks r1 = canonicalKeyOfRecord wal.forks r2) :
    r1.change = r2.change := by
  rcases hValid with ⟨hSys, hAcyc, hBranchUniq, hPrefix, _⟩
  rcases origin_record_exists wal hSys hAcyc hPrefix r1.branchTli r1 hr1 (Nat.le_refl _) with
    ⟨o1, ho1Mem, ho1Tli, ho1Lsn, ho1Ord, ho1Chg, _, _⟩
  rcases origin_record_exists wal hSys hAcyc hPrefix r2.branchTli r2 hr2 (Nat.le_refl _) with
    ⟨o2, ho2Mem, ho2Tli, ho2Lsn, ho2Ord, ho2Chg, _, _⟩
  have hKeyOrig : originTimeline wal.forks r1.branchTli r1.commitLsn =
      originTimeline wal.forks r2.branchTli r2.commitLsn :=
    congrArg CanonicalEventKey.originTimeline hKey
  have hKeyLsn : r1.commitLsn = r2.commitLsn :=
    congrArg CanonicalEventKey.commitLsn hKey
  have hKeyOrd : r1.ordinal = r2.ordinal :=
    congrArg CanonicalEventKey.ordinal hKey
  have hTli : o1.branchTli = o2.branchTli := by
    rw [ho1Tli, ho2Tli]
    exact hKeyOrig
  have hLsn : o1.commitLsn = o2.commitLsn := ho1Lsn.trans (hKeyLsn.trans ho2Lsn.symm)
  have hOrd : o1.ordinal = o2.ordinal := ho1Ord.trans (hKeyOrd.trans ho2Ord.symm)
  have hChg : o1.change = o2.change := hBranchUniq o1 ho1Mem o2 ho2Mem hTli hLsn hOrd
  exact ho1Chg.symm.trans (hChg.trans ho2Chg)

def promoSysId : SystemId := "pg-src-1"
def promoForks : ForkMap := forkMapOfList [{ timeline := 2, parentTimeline := 1, forkLsn := 100 }]
def promoPreChange : LogicalChange := { changeId := 1, correlationKey := some 40, digest := "d40" }
def promoChange1 : LogicalChange := { changeId := 2, correlationKey := some 41, digest := "d41" }
def promoChange2 : LogicalChange := { changeId := 3, correlationKey := some 42, digest := "d42" }

def promoPreT1 : PhysicalWalRecord :=
  { systemId := promoSysId, branchTli := 1, commitLsn := 80, ordinal := 0, change := promoPreChange }
def promoPreT2 : PhysicalWalRecord :=
  { systemId := promoSysId, branchTli := 2, commitLsn := 80, ordinal := 0, change := promoPreChange }
def promoPostT1 : PhysicalWalRecord :=
  { systemId := promoSysId, branchTli := 1, commitLsn := 150, ordinal := 0, change := promoChange1 }
def promoPostT2 : PhysicalWalRecord :=
  { systemId := promoSysId, branchTli := 2, commitLsn := 150, ordinal := 0, change := promoChange2 }

def promoWal : PhysicalWal :=
  { systemId := promoSysId
    forks := promoForks
    records := [promoPreT1, promoPreT2, promoPostT1, promoPostT2] }

private theorem nat_ne_of_beq_false {a b : Nat} (h : (a == b) = false) : a ≠ b :=
  fun heq => by cases heq; simp at h

private theorem promoPreT2_not_origin : ¬ IsOriginRecord promoWal.forks promoPreT2 :=
  fun h => absurd (h 1 100 rfl) (Nat.not_lt_of_ge (Nat.le_add_right 80 20))

private theorem promo_branch_coord_unique : BranchCoordUnique promoWal := by
  intro r1 hr1 r2 hr2 hTli hLsn hOrd
  simp only [promoWal, List.mem_cons, List.not_mem_nil, or_false] at hr1 hr2
  rcases hr1 with rfl | rfl | rfl | rfl <;>
  rcases hr2 with rfl | rfl | rfl | rfl <;>
  first | rfl | exact absurd hTli (nat_ne_of_beq_false rfl) | exact absurd hLsn (nat_ne_of_beq_false rfl)

private theorem promo_unique_origin_change : UniqueOriginChange promoWal := by
  intro o1 ho1 o2 ho2 hOrig1 hOrig2 hId
  simp only [promoWal, List.mem_cons, List.not_mem_nil, or_false] at ho1 ho2
  rcases ho1 with rfl | rfl | rfl | rfl
  · rcases ho2 with rfl | rfl | rfl | rfl
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd hOrig2 promoPreT2_not_origin
    · exact absurd hId (nat_ne_of_beq_false rfl)
    · exact absurd hId (nat_ne_of_beq_false rfl)
  · exact absurd hOrig1 promoPreT2_not_origin
  · rcases ho2 with rfl | rfl | rfl | rfl
    · exact absurd hId (nat_ne_of_beq_false rfl)
    · exact absurd hOrig2 promoPreT2_not_origin
    · exact ⟨rfl, rfl, rfl⟩
    · exact absurd hId (nat_ne_of_beq_false rfl)
  · rcases ho2 with rfl | rfl | rfl | rfl
    · exact absurd hId (nat_ne_of_beq_false rfl)
    · exact absurd hOrig2 promoPreT2_not_origin
    · exact absurd hId (nat_ne_of_beq_false rfl)
    · exact ⟨rfl, rfl, rfl⟩

/-- Raw `(systemId, commitLsn, ordinal)` is NOT unique across a legal timeline promotion,
    whereas timeline-scoped `canonicalKeyOfRecord` separates sibling branches (`originTimeline = 1 ≠ 2`). -/
theorem raw_lsn_non_unique_across_promotion :
    ValidPhysicalWal promoWal ∧
    promoPostT1 ∈ promoWal.records ∧
    promoPostT2 ∈ promoWal.records ∧
    promoPostT1.change ≠ promoPostT2.change ∧
    rawCoordOfRecord promoPostT1 = rawCoordOfRecord promoPostT2 ∧
    canonicalKeyOfRecord promoWal.forks promoPostT1 ≠ canonicalKeyOfRecord promoWal.forks promoPostT2 := by
  refine ⟨⟨?_, ?_, promo_branch_coord_unique, ?_, promo_unique_origin_change⟩, ?_, ?_, ?_, rfl, ?_⟩
  · intro r hr
    simp only [promoWal, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> rfl
  · intro t p f hfk
    simp only [promoWal, promoForks, forkMapOfList, List.find?] at hfk
    split at hfk
    · next h =>
      simp only [beq_iff_eq] at h
      cases hfk
      subst h
      exact Nat.le_add_left 2 0
    · cases hfk
  · intro t2 t1 forkLsn hfk r2 hr2 ht2 hle
    simp only [promoWal, promoForks, forkMapOfList, List.find?] at hfk
    split at hfk
    · next heq =>
      simp only [beq_iff_eq] at heq
      cases hfk
      rw [← heq] at ht2
      simp only [promoWal, List.mem_cons, List.not_mem_nil, or_false] at hr2
      rcases hr2 with rfl | rfl | rfl | rfl
      · cases ht2
      · exact ⟨promoPreT1, List.mem_cons_self, rfl, rfl, rfl, rfl⟩
      · cases ht2
      · exact absurd hle (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (Nat.zero_lt_succ 49)))
    · cases hfk
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  · intro h
    have hId : promoPostT1.change.changeId = promoPostT2.change.changeId :=
      congrArg LogicalChange.changeId h
    cases hId
  · intro h
    have hOrig : (canonicalKeyOfRecord promoWal.forks promoPostT1).originTimeline =
        (canonicalKeyOfRecord promoWal.forks promoPostT2).originTimeline :=
      congrArg CanonicalEventKey.originTimeline h
    have hNe : (1 : Nat) = 2 := hOrig
    cases hNe

end PhysicalWalTheorems

/-! ## Section 2: Observational Indistinguishability of Row Count (41/42) -/

section ConcreteFixtures41_42

def sysSrc41 : SystemId := "pg-src-1"
def sysSink41 : SystemId := "pg-sink-1"
def forks41 : List ForkEntry := [{ timeline := 2, parentTimeline := 1, forkLsn := 100 }]

def ev41 : SourceEvent :=
  { systemId := sysSrc41, branchTli := 1, commitLsn := 80, ordinal := 0
    correlationKey := some 41, digest := "order:41:paid", clientAcked := true }

def ev42 : SourceEvent :=
  { systemId := sysSrc41, branchTli := 2, commitLsn := 120, ordinal := 0
    correlationKey := some 42, digest := "order:42:paid", clientAcked := true }

def sink41_r1 : SinkCommit :=
  { receiptId := { sinkSystemId := sysSink41, sinkTimeline := 1, sinkCommitLsn := 200, ordinal := 0 }
    correlationKey := some 41, digest := "order:41:paid" }

def sink42_r1 : SinkCommit :=
  { receiptId := { sinkSystemId := sysSink41, sinkTimeline := 1, sinkCommitLsn := 210, ordinal := 0 }
    correlationKey := some 42, digest := "order:42:paid" }

def sink42_r2 : SinkCommit :=
  { receiptId := { sinkSystemId := sysSink41, sinkTimeline := 1, sinkCommitLsn := 220, ordinal := 0 }
    correlationKey := some 42, digest := "order:42:paid" }

def src_41_42 : List SourceEvent := [ev41, ev42]
def sinkGood_41_42 : List SinkCommit := [sink41_r1, sink42_r1]
def sinkBad_42_42 : List SinkCommit := [sink42_r1, sink42_r2]

set_option maxRecDepth 8192 in
theorem sha256_0_10_val :
    sha256Bytes (terminalOffsetsJsonBytes [(0, 10)]) =
      "414fcb9ffda7c3015d145eb5585ca327ad99624453e385a083c8902b924855ce" := by
  rfl

set_option maxRecDepth 8192 in
theorem sha256_empty_list_val :
    sha256Bytes (terminalOffsetsJsonBytes []) =
      "4f53cda18c2baa0c0354bb5f9a3ecbe5ed12ab4d8e11ba873c2f11161202b945" := by
  rfl

def mkSealedBundle41 (runId : String) (src : List SourceEvent) (sink : List SinkCommit) : EvidenceBundle :=
  { runId := runId
    systemId := sysSrc41
    promotedTli := 2
    forksList := forks41
    sourceEvents := src
    sinkCommits := sink
    sourceCaptureComplete := true
    sinkCaptureComplete := true
    ancestryValid := true
    uniqueWorkloadKeys := true
    partitionSet := [0]
    sourceTerminalMarker := some { runId := runId, markerSeq := 1, terminalLsn := 150 }
    kafkaPartitionSeals := [{
      runId := runId, partition := 0, sourceTerminalLsn := 150
      terminalOffset := 10, terminalNextOffset := 11, producerAcked := true
    }]
    sinkBarrier := some {
      runId := runId, terminalOffsetsDigest := "414fcb9ffda7c3015d145eb5585ca327ad99624453e385a083c8902b924855ce"
      barrierCommitLsn := 300
      consumerOffsets := [{ partition := 0, committedOffset := 11 }]
    }
    sinkWalDrain := some { runId := runId, drainedLsn := 300 } }

def bGood_41_42 : EvidenceBundle := mkSealedBundle41 "run-41-42" src_41_42 sinkGood_41_42
def bBad_42_42 : EvidenceBundle := mkSealedBundle41 "run-41-42" src_41_42 sinkBad_42_42

/-- Row-count observational indistinguishability bound directly to `src_41_42`,
    `sinkGood_41_42`, and `sinkBad_42_42`: both have `rawRowCount = 2 = 2`, yet `bGood_41_42`
    agrees while `bBad_42_42` emits BOTH `missingEffect 41` and `duplicateEffect 42`. -/
theorem observational_indistinguishability_row_count :
    rawRowCountSrc src_41_42 = 2 ∧
    rawRowCountSink sinkGood_41_42 = 2 ∧
    rawRowCountSink sinkBad_42_42 = 2 ∧
    rawRowCount bGood_41_42 = rawRowCount bBad_42_42 ∧
    reconcile bGood_41_42 = .agree ∧
    reconcile bBad_42_42 = .violation [.missingEffect 41, .duplicateEffect 42] ∧
    ViolationWitness.missingEffect 41 ∈ [.missingEffect 41, .duplicateEffect 42] ∧
    ViolationWitness.duplicateEffect 42 ∈ [.missingEffect 41, .duplicateEffect 42] := by
  have hGood : reconcile bGood_41_42 = .agree := by
    unfold reconcile collectViolations collectMissingWitnesses
    dsimp only [bGood_41_42, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  have hBad : reconcile bBad_42_42 = .violation [.missingEffect 41, .duplicateEffect 42] := by
    unfold reconcile collectViolations collectMissingWitnesses
    dsimp only [bBad_42_42, mkSealedBundle41]
    simp only [isSealedBool, expectedTerminalOffsetsDigest, matchingPartitionSeals,
      List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
      sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
    rfl
  refine ⟨rfl, rfl, rfl, rfl, hGood, hBad, ?_, ?_⟩
  · simp
  · simp

end ConcreteFixtures41_42

/-! ## Section 3: `validateInput`, `ValidInput`, `Attributable`, & Unsealed Prefix Uncertainty -/

section ProtocolSoundness

private theorem checkBool_none_iff {ok : Bool} {msg : String} :
    checkBool ok msg = none ↔ ok = true := by
  cases ok <;> simp [checkBool]

private theorem seqErr_none_iff {a : Option String} {f : Unit → Option String} :
    seqErr a f = none ↔ a = none ∧ f () = none := by
  cases a <;> simp [seqErr]

private theorem bool_imp_iff {a b : Bool} : ((!a || b) = true) ↔ (a = true → b = true) := by
  cases a <;> cases b <;> simp

private theorem string_isEmpty_false_iff {s : String} : s.isEmpty = false ↔ s ≠ "" := by
  constructor
  · intro h1 h2; subst h2; cases h1
  · intro hne
    cases hb : s.isEmpty with
    | false => rfl
    | true => exact absurd (by simpa [String.isEmpty] using hb) hne

private theorem validateCore_none_iff (b : EvidenceBundle) :
    validateCore b = none ↔ b.runId ≠ "" ∧ b.systemId ≠ "" ∧ b.promotedTli > 0 := by
  unfold validateCore
  simp only [seqErr_none_iff, checkBool_none_iff, Bool.not_eq_true',
    string_isEmpty_false_iff, decide_eq_true_eq]

private theorem validateForks_none_iff (b : EvidenceBundle) :
    validateForks b = none ↔
      (∀ fe ∈ b.forksList, fe.timeline > 0 ∧ fe.parentTimeline > 0 ∧ fe.parentTimeline < fe.timeline) ∧
      (∀ e1 ∈ b.forksList, ∀ e2 ∈ b.forksList,
        e1.timeline = e2.timeline → e1.parentTimeline = e2.parentTimeline ∧ e1.forkLsn = e2.forkLsn) := by
  unfold validateForks
  simp only [seqErr_none_iff, checkBool_none_iff, List.all_eq_true, bool_imp_iff,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private theorem validateSource_none_iff (b : EvidenceBundle) :
    validateSource b = none ↔
      (∀ ev ∈ b.sourceEvents, ev.systemId = b.systemId ∧ ev.branchTli > 0) ∧
      (∀ e1 ∈ b.sourceEvents, ∀ e2 ∈ b.sourceEvents,
        sourceCanonicalKey (bundleForks b) e1 = sourceCanonicalKey (bundleForks b) e2 →
        e1.correlationKey = e2.correlationKey ∧ e1.digest = e2.digest ∧ e1.clientAcked = e2.clientAcked) := by
  unfold validateSource
  simp only [seqErr_none_iff, checkBool_none_iff, List.all_eq_true, bool_imp_iff,
    Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, and_assoc]

private theorem validateSink_none_iff (b : EvidenceBundle) :
    validateSink b = none ↔
      (∀ sc ∈ b.sinkCommits, sc.receiptId.sinkSystemId ≠ "" ∧ sc.receiptId.sinkTimeline > 0) ∧
      (∀ s1 ∈ b.sinkCommits, ∀ s2 ∈ b.sinkCommits,
        s1.receiptId = s2.receiptId → s1.correlationKey = s2.correlationKey ∧ s1.digest = s2.digest) := by
  unfold validateSink
  simp only [seqErr_none_iff, checkBool_none_iff, List.all_eq_true, bool_imp_iff,
    Bool.and_eq_true, Bool.not_eq_true', string_isEmpty_false_iff, beq_iff_eq, decide_eq_true_eq]

private theorem validateSeals_none_iff (b : EvidenceBundle) :
    validateSeals b = none ↔
      allNoDup b.partitionSet = true ∧
      (∀ r ∈ b.kafkaPartitionSeals, r.runId = b.runId → r.terminalNextOffset = r.terminalOffset + 1) ∧
      (∀ r1 ∈ b.kafkaPartitionSeals, ∀ r2 ∈ b.kafkaPartitionSeals,
        r1.runId = b.runId → r2.runId = b.runId → r1.partition = r2.partition → r1 = r2) ∧
      (∀ m, b.sourceTerminalMarker = some m → m.runId = b.runId →
        ∀ ev ∈ b.sourceEvents,
          onPromotedHistory (bundleForks b) b.promotedTli ev.branchTli ev.commitLsn = true →
          ev.commitLsn < m.terminalLsn) := by
  unfold validateSeals validateMarkerBound
  simp only [seqErr_none_iff, checkBool_none_iff, List.all_eq_true, bool_imp_iff,
    Bool.and_eq_true, beq_iff_eq, and_imp]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, fun m hm hrun ev hev hon => ?_⟩
    rw [hm] at h4
    simp only [hrun, ↓reduceIte, List.all_eq_true, bool_imp_iff,
      decide_eq_true_eq] at h4
    exact h4 ev hev hon
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h1, h2, h3, ?_⟩
    cases hm : b.sourceTerminalMarker with
    | none => rfl
    | some m =>
      dsimp only
      split
      · next hrun =>
        rw [List.all_eq_true]
        intro ev hev
        rw [bool_imp_iff, decide_eq_true_eq]
        exact h4 m hm hrun ev hev
      · rfl

theorem validateInput_none_iff (b : EvidenceBundle) :
    validateInput b = none ↔ ValidInput b := by
  unfold validateInput ValidInput
  simp only [seqErr_none_iff, validateCore_none_iff, validateForks_none_iff,
    validateSource_none_iff, validateSink_none_iff, validateSeals_none_iff, and_assoc]

theorem checkAttributableBool_eq_true_iff (b : EvidenceBundle) :
    checkAttributableBool b = true ↔ Attributable b := by
  unfold checkAttributableBool Attributable
  simp only [Bool.and_eq_true, List.all_eq_true, and_assoc]

theorem attributable_src_length_le_one (b : EvidenceBundle) (hAttr : Attributable b)
    (k : CorrelationKey) : (survivingSrcForKey b k).length ≤ 1 := by
  unfold survivingSrcForKey
  exact filter_filterMap_length_le_one_of_allNoDup (fun ev => ev.correlationKey)
    (survivingSrcDedup b) k hAttr.2.2.2

theorem isSealed_implies_flags {b : EvidenceBundle} (hSeal : Sealed b) :
    b.ancestryValid = true ∧ b.sourceCaptureComplete = true ∧ b.sinkCaptureComplete = true := by
  unfold Sealed isSealedBool at hSeal
  split at hSeal
  · cases hSeal
  · next h =>
    have hF : (!b.ancestryValid || !b.sourceCaptureComplete || !b.sinkCaptureComplete || b.partitionSet.isEmpty) = false :=
      Bool.eq_false_iff.mpr h
    simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at hF
    exact ⟨hF.1.1.1, hF.1.1.2, hF.1.2⟩

/-- Any bundle satisfying `RawAgreement` satisfies NO `ViolationWitness`. -/
theorem raw_agreement_no_witness (b : EvidenceBundle) (hAgree : RawAgreement b) :
    ∀ w, ¬ WitnessHolds b w := by
  rcases hAgree with ⟨hDiv, hSrc, hSink⟩
  intro w hw
  cases w with
  | missingEffect k =>
    rcases hw with ⟨hLen, hNil⟩
    have hPos : 0 < (survivingSrcForKey b k).length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hLen
    rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hPos) with ⟨ev, hev⟩
    rw [survivingSrcForKey, List.mem_filter] at hev
    rcases hSrc ev hev.1 with ⟨k', hk', sc, hsc, _⟩
    have hkEq : k' = k := by
      have : some k' = some k := hk'.symm.trans (by simpa using hev.2)
      injection this
    rw [← hkEq, hsc] at hNil
    cases hNil
  | duplicateEffect k =>
    rcases hw with ⟨hSinkLen, _⟩
    have hPos : 0 < (sinkCommitsForKey b k).length :=
      Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_succ 1) hSinkLen)
    rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hPos) with ⟨sc, hsc⟩
    rw [sinkCommitsForKey, List.mem_filter] at hsc
    rcases hSink sc hsc.1 with ⟨k', hk', _, hOne⟩
    have hkEq : k' = k := by
      have : some k' = some k := hk'.symm.trans (by simpa using hsc.2)
      injection this
    rw [← hkEq, hOne] at hSinkLen
    exact Nat.not_succ_le_self 1 hSinkLen
  | digestMismatch k =>
    rcases hw with ⟨_, ev, hev, sc, hsc, hNe⟩
    rw [survivingSrcForKey, List.mem_filter] at hev
    rw [sinkCommitsForKey, List.mem_filter] at hsc
    rcases hSrc ev hev.1 with ⟨k', hk', sc', hList, hDig⟩
    have hkEq : k' = k := by
      have : some k' = some k := hk'.symm.trans (by simpa using hev.2)
      injection this
    subst hkEq
    have hscMem : sc ∈ sinkCommitsForKey b k' := List.mem_filter.mpr hsc
    rw [hList, List.mem_singleton] at hscMem
    rw [hscMem] at hNe
    exact hNe hDig
  | orphanSinkEffect k =>
    rcases hw with ⟨hSinkLen, hSrcNil⟩
    have hPos : 0 < (sinkCommitsForKey b k).length := Nat.lt_of_lt_of_le (Nat.zero_lt_succ 0) hSinkLen
    rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hPos) with ⟨sc, hsc⟩
    rw [sinkCommitsForKey, List.mem_filter] at hsc
    rcases hSink sc hsc.1 with ⟨k', hk', hOne, _⟩
    have hkEq : k' = k := by
      have : some k' = some k := hk'.symm.trans (by simpa using hsc.2)
      injection this
    subst hkEq
    rw [hSrcNil] at hOne
    simp at hOne
  | clientAckDivergence k =>
    rcases hw with ⟨ev, hev, _⟩
    rw [hDiv] at hev
    cases hev

def unsealedPrefix_41 : EvidenceBundle :=
  { runId := "run-unsealed-41"
    systemId := sysSrc41
    promotedTli := 2
    forksList := forks41
    sourceEvents := [ev41]
    sinkCommits := []
    sourceCaptureComplete := true
    sinkCaptureComplete := false
    ancestryValid := true
    uniqueWorkloadKeys := true
    partitionSet := [0]
    sourceTerminalMarker := some { runId := "run-unsealed-41", markerSeq := 1, terminalLsn := 100 }
    kafkaPartitionSeals := []
    sinkBarrier := none
    sinkWalDrain := none }

def fullAgree_41 : EvidenceBundle :=
  mkSealedBundle41 "run-unsealed-41" [ev41] [sink41_r1]

def fullDrop_41 : EvidenceBundle :=
  mkSealedBundle41 "run-unsealed-41" [ev41] []

private theorem unsealedPrefix_41_valid : ValidInput unsealedPrefix_41 :=
  (validateInput_none_iff _).mp rfl

private theorem fullAgree_41_valid : ValidInput fullAgree_41 :=
  (validateInput_none_iff _).mp rfl

private theorem fullDrop_41_valid : ValidInput fullDrop_41 :=
  (validateInput_none_iff _).mp rfl

private theorem sealed_fullAgree_41 : Sealed fullAgree_41 := by
  unfold Sealed isSealedBool fullAgree_41 mkSealedBundle41 expectedTerminalOffsetsDigest matchingPartitionSeals
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
    sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
  rfl

private theorem sealed_fullDrop_41 : Sealed fullDrop_41 := by
  unfold Sealed isSealedBool fullDrop_41 mkSealedBundle41 expectedTerminalOffsetsDigest matchingPartitionSeals
  simp only [List.filterMap_cons, List.filterMap_nil, List.find?, List.map,
    sortNatPairs, insertNatPair, beq_self_eq_true, Bool.true_and, sha256_0_10_val]
  rfl

theorem fullAgree_41_admissible : AdmissibleCompletion unsealedPrefix_41 fullAgree_41 := by
  refine ⟨unsealedPrefix_41_valid, fullAgree_41_valid, sealed_fullAgree_41, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro ev hev; exact hev
  · intro sc hsc; cases hsc
  · intro _ _; rfl
  · intro hSeal; cases hSeal
  · intro _ _ k
    have hEval : survivingSrcDedup fullAgree_41 = [ev41] := rfl
    rw [survivingSrcForKey, hEval]
    by_cases hk : k = 41
    · subst hk; decide
    · have hne : (ev41.correlationKey == some k) = false := by
        simp [ev41, show (41 : Nat) ≠ k from fun h => hk h.symm]
      simp [hne]

theorem fullDrop_41_admissible : AdmissibleCompletion unsealedPrefix_41 fullDrop_41 := by
  refine ⟨unsealedPrefix_41_valid, fullDrop_41_valid, sealed_fullDrop_41, rfl, rfl, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; exact ⟨rfl, rfl, rfl⟩
  · intro ev hev; exact hev
  · intro sc hsc; cases hsc
  · intro _ _; rfl
  · intro hSeal; cases hSeal
  · intro _ _ k
    have hEval : survivingSrcDedup fullDrop_41 = [ev41] := rfl
    rw [survivingSrcForKey, hEval]
    by_cases hk : k = 41
    · subst hk; decide
    · have hne : (ev41.correlationKey == some k) = false := by
        simp [ev41, show (41 : Nat) ≠ k from fun h => hk h.symm]
      simp [hne]

theorem fullAgree_41_raw_agreement : RawAgreement fullAgree_41 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro ev hev
    have hSrc : survivingSrcDedup fullAgree_41 = [ev41] := rfl
    rw [hSrc, List.mem_singleton] at hev
    subst hev
    refine ⟨41, rfl, sink41_r1, rfl, rfl⟩
  · intro sc hsc
    have hSink : sinkCommitsDedup fullAgree_41 = [sink41_r1] := rfl
    rw [hSink, List.mem_singleton] at hsc
    subst hsc
    refine ⟨41, rfl, rfl, rfl⟩

theorem fullDrop_41_not_raw_agreement : ¬ RawAgreement fullDrop_41 := by
  intro ⟨_, hSrc, _⟩
  have hSrcEq : survivingSrcDedup fullDrop_41 = [ev41] := rfl
  have hEv : ev41 ∈ survivingSrcDedup fullDrop_41 := by rw [hSrcEq]; exact List.mem_cons_self
  rcases hSrc ev41 hEv with ⟨k, hk, sc, hsc, _⟩
  have hk41 : k = 41 := (Option.some.inj hk).symm
  subst hk41
  have hEmpty : sinkCommitsForKey fullDrop_41 41 = [] := rfl
  rw [hEmpty] at hsc
  cases hsc

/-- For ANY `SoundVerifier v`, an unsealed valid prefix admitting both an agreeing
    delayed completion (`fullAgree_41`) and a dropped completion (`fullDrop_41`)
    MUST return `.unknown` (exhaustive over all 4 constructors of `Verdict`). -/
theorem unsealed_prefix_forces_unknown (v : EvidenceBundle → Verdict) (hSound : SoundVerifier v) :
    ∃ reasons, v unsealedPrefix_41 = .unknown reasons := by
  cases hv : v unsealedPrefix_41 with
  | agree =>
    have hAgree := (hSound.agree_sound unsealedPrefix_41 hv).2 fullDrop_41 fullDrop_41_admissible
    exact False.elim (fullDrop_41_not_raw_agreement hAgree)
  | violation ws =>
    have hViol := hSound.violation_sound unsealedPrefix_41 ws hv
    rcases List.exists_mem_of_ne_nil ws hViol.2.1 with ⟨w, hw⟩
    have hHold := hViol.2.2 w hw fullAgree_41 fullAgree_41_admissible
    exact False.elim (raw_agreement_no_witness fullAgree_41 fullAgree_41_raw_agreement w hHold)
  | unknown reasons =>
    exact ⟨reasons, rfl⟩
  | invalidInput msg =>
    exact False.elim (hSound.valid_not_invalid unsealedPrefix_41 unsealedPrefix_41_valid msg hv)

/-- AdmissibleCompletion is reflexive on valid sealed bundles. -/
theorem admissible_completion_refl_sealed (b : EvidenceBundle)
    (hValid : ValidInput b) (hSeal : Sealed b) :
    AdmissibleCompletion b b :=
  ⟨hValid, hValid, hSeal, rfl, rfl, rfl, fun _ => rfl, fun h => ⟨h, rfl, rfl⟩,
    fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ => ⟨rfl, rfl⟩,
    fun hAttr _ k => attributable_src_length_le_one b hAttr k⟩

private def maxCommitLsn : List SourceEvent → Nat
  | [] => 0
  | ev :: rest => max ev.commitLsn (maxCommitLsn rest)

private theorem le_maxCommitLsn (ev : SourceEvent) :
    ∀ (xs : List SourceEvent), ev ∈ xs → ev.commitLsn ≤ maxCommitLsn xs := by
  intro xs hx
  induction xs with
  | nil => cases hx
  | cons u us ih =>
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private def maxSinkCommitLsn : List SinkCommit → Nat
  | [] => 0
  | sc :: rest => max sc.receiptId.sinkCommitLsn (maxSinkCommitLsn rest)

private theorem le_maxSinkCommitLsn (sc : SinkCommit) :
    ∀ (xs : List SinkCommit), sc ∈ xs → sc.receiptId.sinkCommitLsn ≤ maxSinkCommitLsn xs := by
  intro xs hx
  induction xs with
  | nil => cases hx
  | cons u us ih =>
    cases hx with
    | head => exact Nat.le_max_left _ _
    | tail _ hmem => exact Nat.le_trans (ih hmem) (Nat.le_max_right _ _)

private def mkSealedParts (ps : List Nat) : List Nat :=
  if ps.isEmpty then [0] else ps

private def mkSeal (runId : String) (termLsn p : Nat) : PartitionTerminalReceipt :=
  { runId := runId, partition := p, sourceTerminalLsn := termLsn
    terminalOffset := 1, terminalNextOffset := 2, producerAcked := true }

private def mkConsumerOffset (p : Nat) : PartitionConsumerOffset :=
  { partition := p, committedOffset := 2 }

private def mkSealedCompletion (b : EvidenceBundle) (termLsn barrierLsn : Nat) : EvidenceBundle :=
  let ps := mkSealedParts b.partitionSet
  let seals := ps.map (mkSeal b.runId termLsn)
  let digest := sha256Bytes (terminalOffsetsJsonBytes (sortNatPairs (seals.map fun r => (r.partition, r.terminalOffset))))
  { runId := b.runId
    systemId := b.systemId
    promotedTli := b.promotedTli
    forksList := b.forksList
    sourceEvents := b.sourceEvents
    sinkCommits := b.sinkCommits
    sourceCaptureComplete := true
    sinkCaptureComplete := true
    ancestryValid := true
    uniqueWorkloadKeys := b.uniqueWorkloadKeys
    partitionSet := ps
    sourceTerminalMarker := some { runId := b.runId, markerSeq := 1, terminalLsn := termLsn }
    kafkaPartitionSeals := seals
    sinkBarrier := some {
      runId := b.runId, terminalOffsetsDigest := digest
      barrierCommitLsn := barrierLsn
      consumerOffsets := ps.map mkConsumerOffset
    }
    sinkWalDrain := some { runId := b.runId, drainedLsn := barrierLsn } }

private theorem mkSealedParts_ne_nil (ps : List Nat) : mkSealedParts ps ≠ [] := by
  unfold mkSealedParts
  cases ps with
  | nil => decide
  | cons _ _ => intro h; cases h

private theorem find?_map_mkSeal (runId : String) (termLsn p : Nat) :
    ∀ (qs : List Nat), p ∈ qs →
      (qs.map (mkSeal runId termLsn)).find? (fun r => r.runId == runId && r.partition == p) =
        some (mkSeal runId termLsn p)
  | [], hp => False.elim (by cases hp)
  | q :: qs, hp => by
    simp only [List.map_cons, List.find?_cons, mkSeal, beq_self_eq_true, Bool.true_and]
    by_cases hqp : (q == p) = true
    · have hEq : q = p := beq_iff_eq.mp hqp
      subst hEq
      simp only [beq_self_eq_true]
    · have hFalse : (q == p) = false := Bool.eq_false_iff.mpr hqp
      have hMem : p ∈ qs := by
        cases hp with
        | head => exact absurd (beq_self_eq_true p) (fun ht => hqp ht)
        | tail _ ht => exact ht
      simp only [hFalse]
      exact find?_map_mkSeal runId termLsn p qs hMem

private theorem find?_map_mkSeal_full (runId : String) (termLsn p : Nat) :
    ∀ (qs : List Nat), p ∈ qs →
      (qs.map (mkSeal runId termLsn)).find? (fun r =>
        r.runId == runId && r.partition == p &&
        r.sourceTerminalLsn == termLsn && r.producerAcked &&
        r.terminalNextOffset == r.terminalOffset + 1) =
        some (mkSeal runId termLsn p)
  | [], hp => False.elim (by cases hp)
  | q :: qs, hp => by
    simp only [List.map_cons, List.find?_cons, mkSeal, beq_self_eq_true, Bool.true_and, Bool.and_true]
    by_cases hqp : (q == p) = true
    · have hEq : q = p := beq_iff_eq.mp hqp
      subst hEq
      simp only [beq_self_eq_true]
    · have hFalse : (q == p) = false := Bool.eq_false_iff.mpr hqp
      have hMem : p ∈ qs := by
        cases hp with
        | head => exact absurd (beq_self_eq_true p) (fun ht => hqp ht)
        | tail _ ht => exact ht
      simp only [hFalse]
      exact find?_map_mkSeal_full runId termLsn p qs hMem

private theorem filterMap_find?_mkSeal (runId : String) (termLsn : Nat) (all : List Nat) :
    ∀ (qs : List Nat), (∀ p ∈ qs, p ∈ all) →
      qs.filterMap (fun p => (all.map (mkSeal runId termLsn)).find? (fun r => r.runId == runId && r.partition == p)) =
        qs.map (mkSeal runId termLsn)
  | [], _ => rfl
  | q :: qs, hSub => by
    have hFind := find?_map_mkSeal runId termLsn q all (hSub q List.mem_cons_self)
    simp only [List.filterMap_cons, List.map_cons, hFind]
    exact congrArg (mkSeal runId termLsn q :: ·)
      (filterMap_find?_mkSeal runId termLsn all qs fun p hp => hSub p (List.mem_cons_of_mem q hp))

private theorem isSealedBool_mkSealedCompletion (b : EvidenceBundle) (n m : Nat)
    (hSinkLt : b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn < m + 1) = true)
    (hSinkLe : b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn ≤ m + 1) = true) :
    Sealed (mkSealedCompletion b (n + 1) (m + 1)) := by
  have hEmpty : (mkSealedParts b.partitionSet).isEmpty = false := by
    cases h : mkSealedParts b.partitionSet with
    | nil => exact absurd h (mkSealedParts_ne_nil b.partitionSet)
    | cons _ _ => rfl
  have hMatch : matchingPartitionSeals (mkSealedCompletion b (n + 1) (m + 1)) =
      (mkSealedParts b.partitionSet).map (mkSeal b.runId (n + 1)) := by
    unfold matchingPartitionSeals mkSealedCompletion
    dsimp only
    exact filterMap_find?_mkSeal b.runId (n + 1) (mkSealedParts b.partitionSet) (mkSealedParts b.partitionSet) fun _ h => h
  have hDig : expectedTerminalOffsetsDigest (mkSealedCompletion b (n + 1) (m + 1)) =
      sha256Bytes (terminalOffsetsJsonBytes (sortNatPairs (((mkSealedParts b.partitionSet).map (mkSeal b.runId (n + 1))).map fun r => (r.partition, r.terminalOffset)))) := by
    unfold expectedTerminalOffsetsDigest
    rw [hMatch]
  have hAllParts : (mkSealedParts b.partitionSet).all (fun p =>
      match ((mkSealedParts b.partitionSet).map (mkSeal b.runId (n + 1))).find? (fun r =>
        r.runId == b.runId && r.partition == p &&
        r.sourceTerminalLsn == n + 1 && r.producerAcked &&
        r.terminalNextOffset == r.terminalOffset + 1) with
      | some r =>
        ((mkSealedParts b.partitionSet).map mkConsumerOffset).any (fun co =>
          co.partition == p && decide (co.committedOffset ≥ r.terminalNextOffset))
      | none => false) = true := by
    rw [List.all_eq_true]
    intro p hp
    rw [find?_map_mkSeal_full b.runId (n + 1) p (mkSealedParts b.partitionSet) hp]
    rw [List.any_eq_true]
    refine ⟨mkConsumerOffset p, List.mem_map.mpr ⟨p, hp, rfl⟩, ?_⟩
    simp only [mkConsumerOffset, mkSeal, beq_self_eq_true, Bool.true_and]
    exact decide_eq_true (Nat.le_refl 2)
  unfold Sealed isSealedBool mkSealedCompletion
  dsimp only
  dsimp only [mkSealedCompletion] at hDig
  simp only [Bool.not_true, hEmpty, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
    beq_self_eq_true, Bool.true_and, Nat.succ_pos, Nat.le_refl, decide_true,
    hSinkLt, hSinkLe, Bool.and_true]
  rw [hDig, beq_self_eq_true, Bool.true_and]
  exact hAllParts

/-- Every `ValidInput` bundle admits at least one valid sealed `AdmissibleCompletion`,
    ensuring universal witness soundness quantification is strictly non-vacuous. -/
theorem admissible_completion_exists (b : EvidenceBundle) (hValid : ValidInput b) :
    ∃ full, AdmissibleCompletion b full := by
  by_cases hSeal : Sealed b
  · exact ⟨b, admissible_completion_refl_sealed b hValid hSeal⟩
  · let n := maxCommitLsn b.sourceEvents
    let m := maxSinkCommitLsn b.sinkCommits
    let full := mkSealedCompletion b (n + 1) (m + 1)
    have hValidCopy := hValid
    rcases hValid with ⟨hRun, hSys, hProm, hForks, hForkUniq, hSrc, hSrcCon,
      hSink, hSinkCon, hNoDupParts, _, _, _⟩
    have hPartsNoDup : allNoDup (mkSealedParts b.partitionSet) = true := by
      unfold mkSealedParts
      cases hp : b.partitionSet with
      | nil => rfl
      | cons _ _ => rw [List.isEmpty_cons]; simpa [hp] using hNoDupParts
    have hFullValid : ValidInput full := by
      refine ⟨hRun, hSys, hProm, hForks, hForkUniq, hSrc, hSrcCon, hSink, hSinkCon,
        hPartsNoDup, ?_, ?_, ?_⟩
      · intro r hr _
        simp only [full, mkSealedCompletion, List.mem_map] at hr
        rcases hr with ⟨p, _, rfl⟩
        rfl
      · intro r1 hr1 r2 hr2 _ _ hPartEq
        simp only [full, mkSealedCompletion, List.mem_map] at hr1 hr2
        rcases hr1 with ⟨p1, _, rfl⟩
        rcases hr2 with ⟨p2, _, rfl⟩
        have hpEq : p1 = p2 := hPartEq
        subst hpEq; rfl
      · intro mkr hm _ ev hev _
        cases hm
        exact Nat.lt_succ_of_le (le_maxCommitLsn ev b.sourceEvents hev)
    have hSinkLt : b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn < m + 1) = true :=
      List.all_eq_true.mpr fun sc hsc => decide_eq_true (Nat.lt_succ_of_le (le_maxSinkCommitLsn sc b.sinkCommits hsc))
    have hSinkLe : b.sinkCommits.all (fun sc => sc.receiptId.sinkCommitLsn ≤ m + 1) = true :=
      List.all_eq_true.mpr fun sc hsc => decide_eq_true (Nat.le_trans (le_maxSinkCommitLsn sc b.sinkCommits hsc) (Nat.le_succ _))
    have hPreserveParts : b.partitionSet ≠ [] → full.partitionSet = b.partitionSet := by
      intro hNe
      simp only [full, mkSealedCompletion, mkSealedParts]
      cases hp : b.partitionSet with
      | nil => exact absurd hp hNe
      | cons _ _ => rfl
    refine ⟨full, hValidCopy, hFullValid, isSealedBool_mkSealedCompletion b n m hSinkLt hSinkLe,
      rfl, rfl, rfl, hPreserveParts, fun _ => ⟨rfl, rfl, rfl⟩,
      fun _ h => h, fun _ h => h, fun _ _ => rfl, fun hS => absurd hS hSeal, ?_⟩
    intro hAttr _ k
    have hSameSrc : survivingSrcForKey full k = survivingSrcForKey b k := rfl
    rw [hSameSrc]
    exact attributable_src_length_le_one b hAttr k

/-! ## Section 5: Extension Monotonicity & Witness Soundness -/

private theorem dedupSource_preserves (prefixB fullB : EvidenceBundle)
    (hFullValid : ValidInput fullB)
    (hForks : fullB.forksList = prefixB.forksList)
    (hProm : fullB.promotedTli = prefixB.promotedTli)
    (hSrcSub : ∀ ev ∈ prefixB.sourceEvents, ev ∈ fullB.sourceEvents) :
    ∀ ev ∈ dedupSourceEvents prefixB, ∃ ev' ∈ dedupSourceEvents fullB,
      ev'.correlationKey = ev.correlationKey ∧
      ev'.digest = ev.digest ∧
      ev'.clientAcked = ev.clientAcked ∧
      onPromotedHistory (bundleForks fullB) fullB.promotedTli ev'.branchTli ev'.commitLsn =
        onPromotedHistory (bundleForks prefixB) prefixB.promotedTli ev.branchTli ev.commitLsn := by
  intro ev hev
  have hevRaw : ev ∈ prefixB.sourceEvents := mem_dedupBy _ hev
  have hevFull : ev ∈ fullB.sourceEvents := hSrcSub ev hevRaw
  rcases mem_dedupBy_of_mem (sourceCanonicalKey (bundleForks fullB)) hevFull with ⟨ev', hev', hkEq⟩
  have hCon := hFullValid.2.2.2.2.2.2.1 ev' (mem_dedupBy _ hev') ev hevFull hkEq
  have hOrigin : originTimeline (bundleForks fullB) ev'.branchTli ev'.commitLsn =
      originTimeline (bundleForks fullB) ev.branchTli ev.commitLsn :=
    congrArg CanonicalEventKey.originTimeline hkEq
  have hLsn : ev'.commitLsn = ev.commitLsn :=
    congrArg CanonicalEventKey.commitLsn hkEq
  refine ⟨ev', hev', hCon.1, hCon.2.1, hCon.2.2, ?_⟩
  simp only [onPromotedHistory]
  rw [hOrigin, hLsn]
  simp only [bundleForks, hForks, hProm]

private theorem dedupSink_preserves (prefixB fullB : EvidenceBundle)
    (hFullValid : ValidInput fullB)
    (hSinkSub : ∀ sc ∈ prefixB.sinkCommits, sc ∈ fullB.sinkCommits) :
    ∀ sc ∈ sinkCommitsDedup prefixB, ∃ sc' ∈ sinkCommitsDedup fullB,
      sc'.receiptId = sc.receiptId ∧
      sc'.correlationKey = sc.correlationKey ∧
      sc'.digest = sc.digest := by
  intro sc hsc
  have hscRaw : sc ∈ prefixB.sinkCommits := mem_dedupBy _ hsc
  have hscFull : sc ∈ fullB.sinkCommits := hSinkSub sc hscRaw
  rcases mem_dedupBy_of_mem (fun s : SinkCommit => s.receiptId) hscFull with ⟨sc', hsc', hkEq⟩
  have hCon := hFullValid.2.2.2.2.2.2.2.2.1 sc' (mem_dedupBy _ hsc') sc hscFull hkEq
  exact ⟨sc', hsc', hkEq, hCon.1, hCon.2⟩

private theorem survivingSrcDedup_eq_of (b1 b2 : EvidenceBundle)
    (hf : b1.forksList = b2.forksList) (hp : b1.promotedTli = b2.promotedTli)
    (hs : b1.sourceEvents = b2.sourceEvents) :
    survivingSrcDedup b1 = survivingSrcDedup b2 := by
  simp only [survivingSrcDedup, dedupSourceEvents, bundleForks, hf, hp, hs]

private theorem survivingSrcForKey_eq_of (b1 b2 : EvidenceBundle)
    (hf : b1.forksList = b2.forksList) (hp : b1.promotedTli = b2.promotedTli)
    (hs : b1.sourceEvents = b2.sourceEvents) (k : CorrelationKey) :
    survivingSrcForKey b1 k = survivingSrcForKey b2 k := by
  simp only [survivingSrcForKey, survivingSrcDedup_eq_of b1 b2 hf hp hs]

private theorem sinkCommitsDedup_eq_of (b1 b2 : EvidenceBundle)
    (hs : b1.sinkCommits = b2.sinkCommits) :
    sinkCommitsDedup b1 = sinkCommitsDedup b2 := by
  simp only [sinkCommitsDedup, hs]

private theorem sinkCommitsForKey_eq_of (b1 b2 : EvidenceBundle)
    (hs : b1.sinkCommits = b2.sinkCommits) (k : CorrelationKey) :
    sinkCommitsForKey b1 k = sinkCommitsForKey b2 k := by
  simp only [sinkCommitsForKey, sinkCommitsDedup_eq_of b1 b2 hs]

private theorem collectMissing_holds
    (b full : EvidenceBundle)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSealFix : Sealed b → full.sourceEvents = b.sourceEvents ∧ full.sinkCommits = b.sinkCommits)
    {w : ViolationWitness} (hw : w ∈ collectMissingWitnesses b) :
    WitnessHolds full w := by
  unfold collectMissingWitnesses at hw
  split at hw
  · next hSeal =>
    have hSealProp : Sealed b := hSeal
    have hFlags := isSealed_implies_flags hSealProp
    rcases hAnc hFlags.1 with ⟨_, hForks, hProm⟩
    rcases hSealFix hSealProp with ⟨hSrcEq, hSinkEq⟩
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨k, hkSrc, hMap⟩
    split at hMap
    · next hEmpty =>
      cases hMap
      have hkMem : k ∈ (survivingSrcDedup b).filterMap (fun ev => ev.correlationKey) := by
        rw [mem_sortAndDedup_iff] at hkSrc; exact hkSrc
      rw [List.mem_filterMap] at hkMem
      rcases hkMem with ⟨ev, hev, hevKey⟩
      have hSameSrc := survivingSrcForKey_eq_of full b hForks hProm hSrcEq k
      have hSameSink := sinkCommitsForKey_eq_of full b hSinkEq k
      have hevMem : ev ∈ survivingSrcForKey b k := List.mem_filter.mpr ⟨hev, by simp [hevKey]⟩
      have hPos : (survivingSrcForKey b k).length ≥ 1 := by
        cases hflt : survivingSrcForKey b k with
        | nil => rw [hflt] at hevMem; cases hevMem
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      exact ⟨by rw [hSameSrc]; exact hPos, by rw [hSameSink]; exact List.isEmpty_iff.mp hEmpty⟩
    · cases hMap
  · cases hw

private theorem collectDuplicate_holds
    (b full : EvidenceBundle) (hAttr : Attributable b) (hFullValid : ValidInput full)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSinkSub : ∀ sc ∈ b.sinkCommits, sc ∈ full.sinkCommits)
    (hSrcFix : b.sourceCaptureComplete = true → b.ancestryValid = true → full.sourceEvents = b.sourceEvents)
    (hUniqWork : Attributable b → b.uniqueWorkloadKeys = true → ∀ k, (survivingSrcForKey full k).length ≤ 1)
    {w : ViolationWitness} (hw : w ∈ collectDuplicateWitnesses b) :
    WitnessHolds full w := by
  unfold collectDuplicateWitnesses at hw
  split at hw
  · next hCan =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hCan
    rcases hAnc hCan.1 with ⟨_, hForks, hProm⟩
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨k, _, hMap⟩
    split at hMap
    · next hCond =>
      cases hMap
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hCond
      have hGe2 : (sinkCommitsForKey b k).length ≥ 2 := hCond.2
      have hGe2' : ((dedupByGo (fun sc : SinkCommit => sc.receiptId) [] b.sinkCommits).filter
          (fun sc => sc.correlationKey == some k)).length ≥ 2 := hGe2
      rcases dedupByGo_filter_ge_two (fun sc : SinkCommit => sc.receiptId)
          (fun sc => sc.correlationKey == some k) [] b.sinkCommits hGe2' with
        ⟨s1, hs1, s2, hs2, hk1, hk2, hNeRec⟩
      rcases dedupSink_preserves b full hFullValid hSinkSub s1 hs1 with ⟨s1', hs1', hRec1, hKey1, _⟩
      rcases dedupSink_preserves b full hFullValid hSinkSub s2 hs2 with ⟨s2', hs2', hRec2, hKey2, _⟩
      have hNe' : s1' ≠ s2' := fun heq => hNeRec (by rw [← hRec1, ← hRec2, heq])
      have hSinkGe2 : (sinkCommitsForKey full k).length ≥ 2 :=
        mem_filter_length_ge_two_of_ne hs1' (by simp [hKey1, show s1.correlationKey = some k by simpa using hk1])
          hs2' (by simp [hKey2, show s2.correlationKey = some k by simpa using hk2]) hNe'
      have hSrcLe1 : (survivingSrcForKey full k).length ≤ 1 := by
        rcases hCan.2 with hSrcCap | hWork
        · rw [survivingSrcForKey_eq_of full b hForks hProm (hSrcFix hSrcCap hCan.1) k]
          exact attributable_src_length_le_one b hAttr k
        · exact hUniqWork hAttr hWork k
      exact ⟨hSinkGe2, hSrcLe1⟩
    · cases hMap
  · cases hw

private theorem collectDigest_holds
    (b full : EvidenceBundle) (hAttr : Attributable b) (hFullValid : ValidInput full)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSrcSub : ∀ ev ∈ b.sourceEvents, ev ∈ full.sourceEvents)
    (hSinkSub : ∀ sc ∈ b.sinkCommits, sc ∈ full.sinkCommits)
    (hSrcFix : b.sourceCaptureComplete = true → b.ancestryValid = true → full.sourceEvents = b.sourceEvents)
    (hUniqWork : Attributable b → b.uniqueWorkloadKeys = true → ∀ k, (survivingSrcForKey full k).length ≤ 1)
    {w : ViolationWitness} (hw : w ∈ collectDigestWitnesses b) :
    WitnessHolds full w := by
  unfold collectDigestWitnesses at hw
  split at hw
  · next hCan =>
    simp only [Bool.and_eq_true, Bool.or_eq_true] at hCan
    rcases hAnc hCan.1 with ⟨_, hForks, hProm⟩
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨k, _, hMap⟩
    cases hHead : (survivingSrcForKey b k).head? with
    | none => rw [hHead] at hMap; cases hMap
    | some ev =>
      rw [hHead] at hMap; dsimp only at hMap
      by_cases hAny : (sinkCommitsForKey b k).any (fun sc => sc.digest != ev.digest) = true
      · simp only [hAny, ↓reduceIte, Option.some.injEq] at hMap
        subst hMap
        rw [List.any_eq_true] at hAny
        rcases hAny with ⟨sc, hscMem, hDigNe⟩
        have hevMem : ev ∈ survivingSrcForKey b k := by
          rcases List.head?_eq_some_iff.mp hHead with ⟨ys, hys⟩
          rw [hys]; exact List.mem_cons_self
        rw [survivingSrcForKey, List.mem_filter, survivingSrcDedup, List.mem_filter] at hevMem
        rcases dedupSource_preserves b full hFullValid hForks hProm hSrcSub ev hevMem.1.1 with
          ⟨ev', hev'Dedup, hev'Key, hev'Dig, _, hev'Prom⟩
        have hev'Mem : ev' ∈ survivingSrcForKey full k := by
          rw [survivingSrcForKey, List.mem_filter, survivingSrcDedup, List.mem_filter]
          refine ⟨⟨hev'Dedup, hev'Prom.trans hevMem.1.2⟩, by simpa [hev'Key] using hevMem.2⟩
        rw [sinkCommitsForKey, List.mem_filter] at hscMem
        rcases dedupSink_preserves b full hFullValid hSinkSub sc hscMem.1 with
          ⟨sc', hsc'Dedup, _, hsc'Key, hsc'Dig⟩
        have hsc'Mem : sc' ∈ sinkCommitsForKey full k := by
          rw [sinkCommitsForKey, List.mem_filter]
          exact ⟨hsc'Dedup, by simpa [hsc'Key] using hscMem.2⟩
        have hSrcLe1 : (survivingSrcForKey full k).length ≤ 1 := by
          rcases hCan.2 with hSrcCap | hWork
          · rw [survivingSrcForKey_eq_of full b hForks hProm (hSrcFix hSrcCap hCan.1) k]
            exact attributable_src_length_le_one b hAttr k
          · exact hUniqWork hAttr hWork k
        exact ⟨hSrcLe1, ev', hev'Mem, sc', hsc'Mem, by rw [hsc'Dig, hev'Dig]; exact bne_iff_ne.mp hDigNe⟩
      · have hAnyF := Bool.eq_false_iff.mpr hAny; simp [hAnyF] at hMap
  · cases hw

private theorem collectOrphan_holds
    (b full : EvidenceBundle) (hFullValid : ValidInput full)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSinkSub : ∀ sc ∈ b.sinkCommits, sc ∈ full.sinkCommits)
    (hSrcFix : b.sourceCaptureComplete = true → b.ancestryValid = true → full.sourceEvents = b.sourceEvents)
    {w : ViolationWitness} (hw : w ∈ collectOrphanWitnesses b) :
    WitnessHolds full w := by
  unfold collectOrphanWitnesses at hw
  split at hw
  · next hCan =>
    simp only [Bool.and_eq_true] at hCan
    rcases hAnc hCan.1 with ⟨_, hForks, hProm⟩
    have hSrcEq := hSrcFix hCan.2 hCan.1
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨k, _, hMap⟩
    split at hMap
    · next hBoth =>
      cases hMap
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hBoth
      have hSameSrc := survivingSrcForKey_eq_of full b hForks hProm hSrcEq k
      have hSinkPos : (sinkCommitsForKey b k).length > 0 :=
        List.length_pos_iff.mpr (fun he => by simp [he] at hBoth)
      rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hSinkPos) with ⟨sc, hsc⟩
      rw [sinkCommitsForKey, List.mem_filter] at hsc
      rcases dedupSink_preserves b full hFullValid hSinkSub sc hsc.1 with ⟨sc', hsc'Dedup, _, hsc'Key, _⟩
      have hsc'Mem : sc' ∈ sinkCommitsForKey full k := by
        rw [sinkCommitsForKey, List.mem_filter]
        exact ⟨hsc'Dedup, by simpa [hsc'Key] using hsc.2⟩
      have hFullPos : (sinkCommitsForKey full k).length ≥ 1 := by
        cases hflt : sinkCommitsForKey full k with
        | nil => rw [hflt] at hsc'Mem; cases hsc'Mem
        | cons _ _ => exact Nat.succ_le_succ (Nat.zero_le _)
      exact ⟨hFullPos, hSameSrc.trans (List.isEmpty_iff.mp hBoth.1)⟩
    · cases hMap
  · cases hw

private theorem collectDivergent_holds
    (b full : EvidenceBundle) (hFullValid : ValidInput full)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSrcSub : ∀ ev ∈ b.sourceEvents, ev ∈ full.sourceEvents)
    {w : ViolationWitness} (hw : w ∈ collectDivergentWitnesses b) :
    WitnessHolds full w := by
  unfold collectDivergentWitnesses at hw
  split at hw
  · next hAncTrue =>
    rcases hAnc hAncTrue with ⟨_, hForks, hProm⟩
    rw [List.mem_filterMap] at hw
    rcases hw with ⟨ev, hev, hMap⟩
    cases hk : ev.correlationKey with
    | none => rw [hk] at hMap; cases hMap
    | some k =>
      rw [hk] at hMap; cases hMap
      rw [divergentClientAckDedup, List.mem_filter] at hev
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hev
      rcases dedupSource_preserves b full hFullValid hForks hProm hSrcSub ev hev.1 with
        ⟨ev', hev'Dedup, hev'Key, _, hev'Ack, hev'Prom⟩
      have hev'Div : ev' ∈ divergentClientAckDedup full := by
        rw [divergentClientAckDedup, List.mem_filter]
        exact ⟨hev'Dedup, by simp [hev'Ack, hev.2.1, hev'Prom, hev.2.2]⟩
      exact ⟨ev', hev'Div, hev'Key.trans hk⟩
  · cases hw

private theorem collectViolations_holds_under_extension
    (b full : EvidenceBundle)
    (hAttr : Attributable b)
    (hFullValid : ValidInput full)
    (hAnc : b.ancestryValid = true →
      full.ancestryValid = true ∧ full.forksList = b.forksList ∧ full.promotedTli = b.promotedTli)
    (hSrcSub : ∀ ev ∈ b.sourceEvents, ev ∈ full.sourceEvents)
    (hSinkSub : ∀ sc ∈ b.sinkCommits, sc ∈ full.sinkCommits)
    (hSrcFix : b.sourceCaptureComplete = true → b.ancestryValid = true →
      full.sourceEvents = b.sourceEvents)
    (hSealFix : Sealed b → full.sourceEvents = b.sourceEvents ∧ full.sinkCommits = b.sinkCommits)
    (hUniqWork : Attributable b → b.uniqueWorkloadKeys = true →
      ∀ k, (survivingSrcForKey full k).length ≤ 1)
    {w : ViolationWitness} (hw : w ∈ collectViolations b) :
    WitnessHolds full w := by
  rw [collectViolations, mem_sortAndDedup_iff] at hw
  simp only [List.mem_append] at hw
  rcases hw with (((hMiss | hDup) | hDig) | hOrph) | hDiv
  · exact collectMissing_holds b full hAnc hSealFix hMiss
  · exact collectDuplicate_holds b full hAttr hFullValid hAnc hSinkSub hSrcFix hUniqWork hDup
  · exact collectDigest_holds b full hAttr hFullValid hAnc hSrcSub hSinkSub hSrcFix hUniqWork hDig
  · exact collectOrphan_holds b full hFullValid hAnc hSinkSub hSrcFix hOrph
  · exact collectDivergent_holds b full hFullValid hAnc hSrcSub hDiv

theorem collectViolations_holds_self (b : EvidenceBundle)
    (hValid : ValidInput b) (hAttr : Attributable b)
    {w : ViolationWitness} (hw : w ∈ collectViolations b) :
    WitnessHolds b w :=
  collectViolations_holds_under_extension b b hAttr hValid
    (fun h => ⟨h, rfl, rfl⟩) (fun _ h => h) (fun _ h => h)
    (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)
    (fun hA _ k => attributable_src_length_le_one b hA k) hw

private theorem reconcile_of_validate_none (b : EvidenceBundle)
    (hVal : validateInput b = none) :
    (checkAttributableBool b = false → reconcile b = .unknown (collectUnknownReasons b)) ∧
    (checkAttributableBool b = true → (collectViolations b).isEmpty = false →
      reconcile b = .violation (collectViolations b)) ∧
    (checkAttributableBool b = true → (collectViolations b).isEmpty = true →
      isSealedBool b = false → reconcile b = .unknown (collectUnknownReasons b)) ∧
    (checkAttributableBool b = true → (collectViolations b).isEmpty = true →
      isSealedBool b = true → reconcile b = .agree) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hA; unfold reconcile; rw [hVal, hA]; rfl
  · intro hA hV; unfold reconcile; rw [hVal, hA]; dsimp only; rw [hV]; rfl
  · intro hA hV hS; unfold reconcile; rw [hVal, hA]; dsimp only; rw [hV, hS]; rfl
  · intro hA hV hS; unfold reconcile; rw [hVal, hA]; dsimp only; rw [hV, hS]; rfl

private theorem reconcile_eq_violation_elim (b : EvidenceBundle) (ws : List ViolationWitness)
    (hViol : reconcile b = .violation ws) :
    validateInput b = none ∧ checkAttributableBool b = true ∧
      collectViolations b ≠ [] ∧ ws = collectViolations b := by
  unfold reconcile at hViol
  cases hVal : validateInput b with
  | some _ => rw [hVal] at hViol; cases hViol
  | none =>
    rw [hVal] at hViol
    cases hA : checkAttributableBool b with
    | false => rw [hA] at hViol; cases hViol
    | true =>
      rw [hA] at hViol; dsimp only at hViol
      cases hV : (collectViolations b).isEmpty with
      | false =>
        rw [hV] at hViol; cases hViol
        exact ⟨rfl, rfl, (fun hNil => by rw [hNil] at hV; cases hV), rfl⟩
      | true =>
        rw [hV] at hViol
        cases hS : isSealedBool b <;> rw [hS] at hViol <;> cases hViol

private theorem reconcile_eq_agree_elim (b : EvidenceBundle)
    (hAgr : reconcile b = .agree) :
    validateInput b = none ∧ checkAttributableBool b = true ∧
      collectViolations b = [] ∧ isSealedBool b = true := by
  unfold reconcile at hAgr
  cases hVal : validateInput b with
  | some _ => rw [hVal] at hAgr; cases hAgr
  | none =>
    rw [hVal] at hAgr
    cases hA : checkAttributableBool b with
    | false => rw [hA] at hAgr; cases hAgr
    | true =>
      rw [hA] at hAgr; dsimp only at hAgr
      cases hV : (collectViolations b).isEmpty with
      | false => rw [hV] at hAgr; cases hAgr
      | true =>
        rw [hV] at hAgr
        cases hS : isSealedBool b with
        | false => rw [hS] at hAgr; cases hAgr
        | true => exact ⟨rfl, rfl, List.isEmpty_iff.mp hV, rfl⟩

/-- Witness soundness for `reconcile`: whenever `reconcile b = .violation ws`,
    `b` is valid, `ws ≠ []`, and EVERY witness holds in EVERY `AdmissibleCompletion b full`. -/
theorem reconcile_violation_sound (b : EvidenceBundle) (ws : List ViolationWitness)
    (hViol : reconcile b = .violation ws) :
    ValidInput b ∧ ws ≠ [] ∧
    ∀ w ∈ ws, ∀ full, AdmissibleCompletion b full → WitnessHolds full w := by
  rcases reconcile_eq_violation_elim b ws hViol with ⟨hVal, hAttrBool, hWsNe, rfl⟩
  have hValid : ValidInput b := (validateInput_none_iff b).mp hVal
  have hAttr : Attributable b := (checkAttributableBool_eq_true_iff b).mp hAttrBool
  refine ⟨hValid, hWsNe, fun w hw full hComp => ?_⟩
  rcases hComp with ⟨_, hFullValid, _, _, _, _, _, hAnc, hSrcSub, hSinkSub, hSrcFix, hSealFix, hUniqWork⟩
  exact collectViolations_holds_under_extension b full hAttr hFullValid
    hAnc hSrcSub hSinkSub hSrcFix hSealFix hUniqWork hw

private theorem collectViolations_mem_missing {b k}
    (h : ViolationWitness.missingEffect k ∈ collectMissingWitnesses b) :
    ViolationWitness.missingEffect k ∈ collectViolations b := by
  rw [collectViolations, mem_sortAndDedup_iff]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h)))))))

private theorem collectViolations_mem_dup {b k}
    (h : ViolationWitness.duplicateEffect k ∈ collectDuplicateWitnesses b) :
    ViolationWitness.duplicateEffect k ∈ collectViolations b := by
  rw [collectViolations, mem_sortAndDedup_iff]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))))))

private theorem collectViolations_mem_digest {b k}
    (h : ViolationWitness.digestMismatch k ∈ collectDigestWitnesses b) :
    ViolationWitness.digestMismatch k ∈ collectViolations b := by
  rw [collectViolations, mem_sortAndDedup_iff]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))))

private theorem collectViolations_mem_orphan {b k}
    (h : ViolationWitness.orphanSinkEffect k ∈ collectOrphanWitnesses b) :
    ViolationWitness.orphanSinkEffect k ∈ collectViolations b := by
  rw [collectViolations, mem_sortAndDedup_iff]
  exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h)))

private theorem collectViolations_mem_div {b k}
    (h : ViolationWitness.clientAckDivergence k ∈ collectDivergentWitnesses b) :
    ViolationWitness.clientAckDivergence k ∈ collectViolations b := by
  rw [collectViolations, mem_sortAndDedup_iff]
  exact List.mem_append.mpr (.inr h)

/-- Exact equivalence characterization of `reconcile b = .agree`. -/
theorem reconcile_agree_iff (b : EvidenceBundle) :
    reconcile b = .agree ↔ ValidInput b ∧ Sealed b ∧ Attributable b ∧ RawAgreement b := by
  constructor
  · intro hAgr
    rcases reconcile_eq_agree_elim b hAgr with ⟨hVal, hAttrBool, hViolNil, hSeal⟩
    have hValid : ValidInput b := (validateInput_none_iff b).mp hVal
    have hAttr : Attributable b := (checkAttributableBool_eq_true_iff b).mp hAttrBool
    have hFlags := isSealed_implies_flags hSeal
    have hCan : (b.ancestryValid && (b.sourceCaptureComplete || b.uniqueWorkloadKeys)) = true := by
      rw [hFlags.1, hFlags.2.1]; rfl
    have hCanOrph : (b.ancestryValid && b.sourceCaptureComplete) = true := by
      rw [hFlags.1, hFlags.2.1]; rfl
    have hDivNil : divergentClientAckDedup b = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro ev hev
      have hSome := hAttr.2.1 ev hev
      cases hk : ev.correlationKey with
      | none => rw [hk] at hSome; cases hSome
      | some k =>
        have hw : ViolationWitness.clientAckDivergence k ∈ collectDivergentWitnesses b := by
          simp only [collectDivergentWitnesses, hFlags.1, ↓reduceIte, List.mem_filterMap]
          exact ⟨ev, hev, by rw [hk]; rfl⟩
        have hw' := collectViolations_mem_div hw
        rw [hViolNil] at hw'; cases hw'
    have hSrcMatch : ∀ ev ∈ survivingSrcDedup b, ∃ k, ev.correlationKey = some k ∧
        ∃ sc, sinkCommitsForKey b k = [sc] ∧ sc.digest = ev.digest := by
      intro ev hev
      have hSome := hAttr.1 ev hev
      cases hk : ev.correlationKey with
      | none => rw [hk] at hSome; cases hSome
      | some k =>
        have hkMem : k ∈ sortAndDedup ((survivingSrcDedup b).filterMap (fun e => e.correlationKey)) := by
          rw [mem_sortAndDedup_iff, List.mem_filterMap]
          exact ⟨ev, hev, hk⟩
        have hSinkNotEmpty : (sinkCommitsForKey b k).isEmpty = false := by
          cases hEmp : (sinkCommitsForKey b k).isEmpty with
          | false => rfl
          | true =>
            have hw : ViolationWitness.missingEffect k ∈ collectMissingWitnesses b := by
              simp only [collectMissingWitnesses, hSeal, ↓reduceIte, List.mem_filterMap]
              exact ⟨k, hkMem, by rw [hEmp]; rfl⟩
            have hw' := collectViolations_mem_missing hw
            rw [hViolNil] at hw'; cases hw'
        have hSinkNotGe2 : ¬ ((sinkCommitsForKey b k).length ≥ 2) := by
          intro hGe2
          have hPos : 0 < (sinkCommitsForKey b k).length :=
            Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_trans (Nat.le_succ 1) hGe2)
          rcases List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp hPos) with ⟨sc0, hsc0⟩
          rw [sinkCommitsForKey, List.mem_filter] at hsc0
          have hkSinkMem : k ∈ sortAndDedup ((sinkCommitsDedup b).filterMap (fun s => s.correlationKey)) := by
            rw [mem_sortAndDedup_iff, List.mem_filterMap]
            exact ⟨sc0, hsc0.1, by simpa using hsc0.2⟩
          have hkSrcNotEmpty : (survivingSrcForKey b k).isEmpty = false := by
            cases hS : (survivingSrcForKey b k).isEmpty with
            | false => rfl
            | true =>
              have hevMem : ev ∈ survivingSrcForKey b k := by
                rw [survivingSrcForKey, List.mem_filter]; exact ⟨hev, by rw [hk]; exact beq_self_eq_true _⟩
              cases hSL : survivingSrcForKey b k with
              | nil => rw [hSL] at hevMem; cases hevMem
              | cons _ _ => rw [hSL] at hS; cases hS
          have hw : ViolationWitness.duplicateEffect k ∈ collectDuplicateWitnesses b := by
            simp only [collectDuplicateWitnesses, hCan, ↓reduceIte, List.mem_filterMap]
            exact ⟨k, hkSinkMem, by simp only [hkSrcNotEmpty, hGe2, Bool.not_false, Bool.true_and, decide_true, ↓reduceIte]⟩
          have hw' := collectViolations_mem_dup hw
          rw [hViolNil] at hw'; cases hw'
        cases hList : sinkCommitsForKey b k with
        | nil => rw [hList] at hSinkNotEmpty; cases hSinkNotEmpty
        | cons sc rest =>
          cases rest with
          | cons sc2 rest2 =>
            exfalso; apply hSinkNotGe2
            rw [hList]; exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
          | nil =>
            have hSrcEqList : survivingSrcForKey b k = [ev] := by
              have hLe1 := attributable_src_length_le_one b hAttr k
              have hevIn : ev ∈ survivingSrcForKey b k := by
                rw [survivingSrcForKey, List.mem_filter]
                exact ⟨hev, by rw [hk]; exact beq_self_eq_true (some k)⟩
              cases hS : survivingSrcForKey b k with
              | nil => rw [hS] at hevIn; cases hevIn
              | cons ev0 r0 =>
                cases r0 with
                | cons _ _ =>
                  rw [hS] at hLe1
                  exact absurd (Nat.le_trans (Nat.succ_le_succ (Nat.succ_pos _)) hLe1) (Nat.not_succ_le_self 1)
                | nil =>
                  rw [hS, List.mem_singleton] at hevIn
                  subst hevIn
                  rfl
            have hDigEq : sc.digest = ev.digest := by
              by_cases hEqDig : sc.digest = ev.digest
              · exact hEqDig
              · have hBne : (sc.digest != ev.digest) = true := bne_iff_ne.mpr hEqDig
                have hw : ViolationWitness.digestMismatch k ∈ collectDigestWitnesses b := by
                  simp only [collectDigestWitnesses, hCan, ↓reduceIte, List.mem_filterMap]
                  refine ⟨k, hkMem, ?_⟩
                  rw [hSrcEqList, List.head?_cons, hList]; dsimp only
                  rw [List.any_cons, hBne]; rfl
                have hw' := collectViolations_mem_digest hw
                rw [hViolNil] at hw'; cases hw'
            exact ⟨k, rfl, sc, hList, hDigEq⟩
    have hSinkMatch : ∀ sc ∈ sinkCommitsDedup b, ∃ k, sc.correlationKey = some k ∧
        (survivingSrcForKey b k).length = 1 ∧ (sinkCommitsForKey b k).length = 1 := by
      intro sc hsc
      have hSome := hAttr.2.2.1 sc hsc
      cases hk : sc.correlationKey with
      | none => rw [hk] at hSome; cases hSome
      | some k =>
        have hSinkIn : sc ∈ sinkCommitsForKey b k := by
          rw [sinkCommitsForKey, List.mem_filter]
          exact ⟨hsc, by rw [hk]; exact beq_self_eq_true (some k)⟩
        have hSrcNotNil : survivingSrcForKey b k ≠ [] := by
          intro hSrcNil
          have hkSinkMem : k ∈ sortAndDedup ((sinkCommitsDedup b).filterMap (fun s => s.correlationKey)) := by
            rw [mem_sortAndDedup_iff, List.mem_filterMap]
            exact ⟨sc, hsc, hk⟩
          have hSinkNotEmp : (sinkCommitsForKey b k).isEmpty = false := by
            cases hL : sinkCommitsForKey b k with
            | nil => rw [hL] at hSinkIn; cases hSinkIn
            | cons _ _ => rfl
          have hw : ViolationWitness.orphanSinkEffect k ∈ collectOrphanWitnesses b := by
            simp only [collectOrphanWitnesses, hCanOrph, ↓reduceIte, List.mem_filterMap]
            refine ⟨k, hkSinkMem, ?_⟩
            rw [hSrcNil, List.isEmpty_nil, hSinkNotEmp]; rfl
          have hw' := collectViolations_mem_orphan hw
          rw [hViolNil] at hw'; cases hw'
        rcases List.exists_mem_of_ne_nil _ hSrcNotNil with ⟨ev, hev⟩
        rw [survivingSrcForKey, List.mem_filter] at hev
        rcases hSrcMatch ev hev.1 with ⟨k', hk', sc', hscList, _⟩
        have hkEq : k' = k := by
          have : some k' = some k := hk'.symm.trans (by simpa using hev.2)
          injection this
        subst hkEq
        have hSrcLe1 := attributable_src_length_le_one b hAttr k'
        have hSrcPos : 0 < (survivingSrcForKey b k').length := List.length_pos_iff.mpr hSrcNotNil
        refine ⟨k', rfl, Nat.le_antisymm hSrcLe1 hSrcPos, ?_⟩
        rw [hscList]; rfl
    exact ⟨hValid, hSeal, hAttr, hDivNil, hSrcMatch, hSinkMatch⟩
  · intro ⟨hValid, hSeal, hAttr, hAgree⟩
    have hVal : validateInput b = none := (validateInput_none_iff b).mpr hValid
    have hAttrBool : checkAttributableBool b = true := (checkAttributableBool_eq_true_iff b).mpr hAttr
    have hViolNil : collectViolations b = [] := by
      rw [List.eq_nil_iff_forall_not_mem]
      intro w hw
      exact raw_agreement_no_witness b hAgree w (collectViolations_holds_self b hValid hAttr hw)
    exact (reconcile_of_validate_none b hVal).2.2.2 hAttrBool (by rw [hViolNil]; rfl) hSeal

/-- Completeness on valid sealed attributable mismatches: `reconcile` NEVER stays silent
    or returns `UNKNOWN` on a valid sealed mismatch; it emits a non-empty violation list. -/
theorem reconcile_sealed_mismatch_complete (b : EvidenceBundle)
    (hValid : ValidInput b) (hSeal : Sealed b) (hAttr : Attributable b)
    (hMismatch : ¬ RawAgreement b) :
    ∃ ws, reconcile b = .violation ws ∧ ws ≠ [] := by
  have hVal : validateInput b = none := (validateInput_none_iff b).mpr hValid
  have hAttrBool : checkAttributableBool b = true := (checkAttributableBool_eq_true_iff b).mpr hAttr
  have hViolNe : collectViolations b ≠ [] := by
    intro hNil
    have hAgreeVerdict : reconcile b = .agree :=
      (reconcile_of_validate_none b hVal).2.2.2 hAttrBool (by rw [hNil]; rfl) hSeal
    exact hMismatch ((reconcile_agree_iff b).mp hAgreeVerdict).2.2.2
  have hNotEmpty : (collectViolations b).isEmpty = false := by
    cases h : collectViolations b with
    | nil => exact absurd h hViolNe
    | cons _ _ => rfl
  exact ⟨collectViolations b, (reconcile_of_validate_none b hVal).2.1 hAttrBool hNotEmpty, hViolNe⟩

private theorem unattributable_mem_collectUnknownReasons (b : EvidenceBundle)
    (hNot : checkAttributableBool b = false) :
    UnknownReason.unattributable ∈ collectUnknownReasons b := by
  rw [collectUnknownReasons, mem_sortAndDedup_iff]
  apply List.mem_append.mpr
  left
  rw [hNot]; exact List.mem_cons_self

/-- Unattributable bundles (missing correlation keys or colliding non-unique correlation keys)
    always return `.unknown` with a non-empty reason list when input is valid. -/
theorem reconcile_unattributable_unknown (b : EvidenceBundle)
    (hValid : ValidInput b) (hNotAttr : ¬ Attributable b) :
    ∃ rs, reconcile b = .unknown rs ∧ rs ≠ [] := by
  have hVal : validateInput b = none := (validateInput_none_iff b).mpr hValid
  have hAttrFalse : checkAttributableBool b = false := by
    cases hb : checkAttributableBool b
    · rfl
    · exact False.elim (hNotAttr ((checkAttributableBool_eq_true_iff b).mp hb))
  refine ⟨collectUnknownReasons b, (reconcile_of_validate_none b hVal).1 hAttrFalse, ?_⟩
  intro hNil
  have hMem := unattributable_mem_collectUnknownReasons b hAttrFalse
  rw [hNil] at hMem
  cases hMem

/-- `reconcile` itself satisfies `SoundVerifier`. -/
theorem reconcile_is_sound_verifier : SoundVerifier reconcile where
  valid_not_invalid := by
    intro b hValid msg hInv
    have hVal : validateInput b = none := (validateInput_none_iff b).mpr hValid
    rcases reconcile_of_validate_none b hVal with ⟨h1, h2, h3, h4⟩
    cases hA : checkAttributableBool b with
    | false => rw [h1 hA] at hInv; cases hInv
    | true =>
      cases hV : (collectViolations b).isEmpty with
      | false => rw [h2 hA hV] at hInv; cases hInv
      | true =>
        cases hS : isSealedBool b with
        | false => rw [h3 hA hV hS] at hInv; cases hInv
        | true => rw [h4 hA hV hS] at hInv; cases hInv
  agree_sound := by
    intro b hAgr
    have h := (reconcile_agree_iff b).mp hAgr
    refine ⟨h.1, ?_⟩
    intro full hComp
    rcases hComp with ⟨_, _, _, _, _, _, _, hAnc, _, _, _, hSealFix, _⟩
    have hFlags := isSealed_implies_flags h.2.1
    rcases hAnc hFlags.1 with ⟨_, hForks, hProm⟩
    rcases hSealFix h.2.1 with ⟨hSrcEq, hSinkEq⟩
    rcases h.2.2.2 with ⟨hDiv, hSrc, hSink⟩
    have hEqSrc := survivingSrcDedup_eq_of full b hForks hProm hSrcEq
    have hEqSink := sinkCommitsDedup_eq_of full b hSinkEq
    have hEqSrcKey := fun k => survivingSrcForKey_eq_of full b hForks hProm hSrcEq k
    have hEqSinkKey := fun k => sinkCommitsForKey_eq_of full b hSinkEq k
    refine ⟨?_, ?_, ?_⟩
    · rw [divergentClientAckDedup, dedupSourceEvents, bundleForks, hForks, hProm, hSrcEq]
      exact hDiv
    · rw [hEqSrc]
      intro ev hev
      rcases hSrc ev hev with ⟨k, hk, sc, hsc, hdig⟩
      exact ⟨k, hk, sc, by rw [hEqSinkKey]; exact hsc, hdig⟩
    · rw [hEqSink]
      intro sc hsc
      rcases hSink sc hsc with ⟨k, hk, h1, h2⟩
      exact ⟨k, hk, by rw [hEqSrcKey]; exact h1, by rw [hEqSinkKey]; exact h2⟩
  violation_sound := reconcile_violation_sound

end ProtocolSoundness

end PgFailoverVerify
