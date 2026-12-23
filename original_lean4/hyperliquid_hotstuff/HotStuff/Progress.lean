import HotStuff.Replica

namespace HotStuff
open Block

variable {c : Committee} {L M : Log} {good : Group} {bs : List Block} {a b : Block}

/-- All previously available signatures remain available. -/
def Preserves (L M : Log) := ∀ i, ∀ b ∈ L i, b ∈ M i

theorem Preserves.trans {N : Log} (h : Preserves L M) (k : Preserves M N) :
    Preserves L N := fun i b hb => k i b (h i b hb)

theorem Certified.persist (h : Certified c L b) (keep : Preserves L M) :
    Certified c M b := by
  induction h with
  | genesis => exact .genesis
  | @node p v d _ hv hq ih =>
    refine .node ih hv (Nat.le_trans hq (Nat.mul_le_mul_left 3 ?_))
    apply Committee.mono
    intro i _ hi
    simp only [signers, decide_eq_true_eq] at hi ⊢
    exact keep i _ hi

theorem Legal.persist (h : Legal c L bs) (keep : Preserves L M) : Legal c M bs := by
  induction h with
  | start => exact .start
  | vote _ ok ih => exact .vote ih { ok with justify := ok.justify.persist keep }

theorem Certified.newer (ha : Certified c L a) (hb : Certified c L b) :
    Certified c L (HotStuff.newer a b) := by
  unfold HotStuff.newer
  split <;> assumption

/-- A non-genesis lock always comes with knowledge of a strictly higher QC.
Consequently ties between maximal reports cannot block a safe proposal. -/
theorem Legal.report (h : Legal c L bs) :
    Certified c L (state bs).highQC ∧ Certified c L (state bs).lockedQC ∧
    (state bs).highQC.view ≤ (state bs).last ∧
    ((state bs).lockedQC = genesis ∨
      (state bs).lockedQC.view < (state bs).highQC.view) := by
  induction h with
  | start => exact ⟨.genesis, .genesis, Nat.le_refl _, .inl rfl⟩
  | @vote tail b _ ok ih =>
    obtain ⟨hc, lc, bound, gap⟩ := ih
    have h₁ := ok.fresh
    have h₂ := ok.valid
    have h₃ := ok.justify
    simp only [state]
    refine ⟨hc.newer h₃, lc.newer h₃.parent, ?_, ?_⟩
    · rw [newer_view]; omega
    rw [newer_view (state tail).highQC]
    unfold newer
    split
    · by_cases e : b.parent = genesis
      · left; rw [grand, e]; rfl
      · right; exact Nat.lt_of_lt_of_le (h₃.older e) (Nat.le_max_right ..)
    · exact gap.imp_right fun h => Nat.lt_of_lt_of_le h (Nat.le_max_left ..)

def responders (c : Committee) (good : Group) := c.members.filter good

def selectHigh (L : Log) : List Voter → Block
  | [] => genesis
  | i :: is => newer (state (L i)).highQC (selectHigh L is)

def high (c : Committee) (L : Log) (good : Group) := selectHigh L (responders c good)

theorem high_certified (h : Honest c L good) : Certified c L (high c L good) := by
  have aux (is : List Voter) (ok : ∀ i ∈ is, Legal c L (L i)) :
      Certified c L (selectHigh L is) := by
    induction is with
    | nil => exact .genesis
    | cons i is ih =>
      exact (ok i (by simp)).report.1.newer (ih fun j hj => ok j (by simp [hj]))
  apply aux
  intro i hi
  obtain ⟨hm, hg⟩ := List.mem_filter.mp hi
  exact h i hm hg

theorem select_bound (is : List Voter) (i : Voter) (hi : i ∈ is) :
    (state (L i)).highQC.view ≤ (selectHigh L is).view := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [selectHigh, newer_view]
    rcases List.mem_cons.mp hi with rfl | h
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih h) (Nat.le_max_right ..)

theorem safeNode_high (h : Honest c L good) (i : Voter) (hi : i ∈ c.members)
    (hg : good i) (v d : Nat) : SafeNode (state (L i)) (.node (high c L good) v d) := by
  rcases (h i hi hg).report.2.2.2 with e | lt
  · left; rw [e]; exact root _
  · right
    exact Nat.lt_of_lt_of_le lt (select_bound (responders c good) i
      (List.mem_filter.mpr ⟨hi, hg⟩))

/-- The round appends only committee votes from honest participants. -/
def collect (c : Committee) (L : Log) (good : Group) (b : Block) : Log :=
  fun i => if i ∈ c.members ∧ good i then b :: L i else L i

structure Round (c : Committee) (good : Group) (L : Log) (b : Block) (M : Log) : Prop where
  enabled : ∀ i ∈ c.members, good i → CanVote c L (state (L i)) b
  result : M = collect c L good b

theorem Round.keep (r : Round c good L b M) : Preserves L M := by
  intro i x hx
  rw [r.result, collect]
  split
  · exact List.mem_cons_of_mem _ hx
  · exact hx

theorem Round.localLog (r : Round c good L b M) (i : Voter) (hi : i ∈ c.members)
    (hg : good i) : M i = b :: L i := by
  simp [r.result, collect, hi, hg]

theorem Round.honest (r : Round c good L b M) (h : Honest c L good) : Honest c M good := by
  intro i hi hg
  rw [r.localLog i hi hg]
  exact (Legal.vote (h i hi hg) (r.enabled i hi hg)).persist r.keep

theorem Round.qc (r : Round c good L b M) (q : c.Quorum good) : QC c M b := by
  refine Nat.le_trans q (Nat.mul_le_mul_left 3 (Committee.mono ?_))
  intro i hi hg
  simp [signers, r.localLog i hi hg]

/-- Immediately after a successful round, its QC dominates every participating lock. -/
theorem Round.next (r : Round c good L b M) (h : Honest c L good)
    (cert : Certified c M b) (d : Nat) :
    let x := node b (b.view + 1) d
    Round c good M x (collect c M good x) := by
  refine ⟨?_, rfl⟩
  intro i hi hg
  have rep := ((r.honest h) i hi hg).report
  rw [r.localLog i hi hg] at rep ⊢
  refine ⟨cert, Nat.lt_succ_self _, Nat.lt_succ_self _, ?_⟩
  rcases rep.2.2.2 with e | lt
  · left; rw [e]; exact root _
  · right; exact Nat.lt_of_lt_of_le lt rep.2.2.1

end HotStuff
