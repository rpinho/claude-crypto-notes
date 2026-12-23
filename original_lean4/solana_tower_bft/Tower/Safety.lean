import Tower.Audit

namespace Tower

/-- Charge the overlap to a predicate proved pointwise on the actual accounts. -/
theorem weighted_overlap (c : Committee) (p q bad : Id → Bool)
    (charge : ∀ i ∈ c.ids, p i = true → q i = true → bad i = true) :
    c.stake p + c.stake q ≤ c.total + c.stake bad := by
  unfold Committee.total Committee.stake
  revert charge
  induction c.ids with
  | nil => simp [weight]
  | cons i ids ih =>
    intro charge
    have tail := ih (fun j hj => charge j (by simp [hj]))
    have head := charge i (by simp)
    cases hp : p i <;> cases hq : q i <;> cases hb : bad i <;>
      simp [weight, hp, hq, hb] at head ⊢ <;> omega

theorem third_accountability {c : Committee} {p q bad : Id → Bool}
    (hp : Confirmed c p) (hq : Confirmed c q)
    (charge : ∀ i ∈ c.ids, p i = true → q i = true → bad i = true) :
    c.total ≤ 3 * c.stake bad := by
  have := weighted_overlap c p q bad charge
  unfold Confirmed at *
  omega

theorem switch_gt_third {c : Committee} {p : Id → Bool} (h : SwitchProof c p) :
    c.total < 3 * c.stake p := by
  have pos : 0 < c.total := c.positive
  unfold SwitchProof at h
  omega

theorem switch_overlap {c : Committee} {p q bad : Id → Bool}
    (hp : Confirmed c p) (hq : SwitchProof c q)
    (charge : ∀ i ∈ c.ids, p i = true → q i = true → bad i = true) :
    7 * c.total ≤ 150 * c.stake bad := by
  have := weighted_overlap c p q bad charge
  unfold Confirmed at hp
  unfold SwitchProof at hq
  omega

/-- A common stake snapshot, with each account's tower and subsequent signed slots. -/
structure Replay (c : Committee) (horizon : Slot) where
  initial : Id → State
  logs : Id → List Slot
  bounded : ∀ i ∈ c.ids, (initial i).votes.length ≤ capacity
  through : ∀ i ∈ c.ids, ∀ s ∈ logs i, s ≤ horizon

namespace Replay

variable {c : Committee} {b : Slot} (r : Replay c b)

def signed (i : Id) : Bool := (r.logs i).contains b
def guilty (f : Tree) (i : Id) := breach f (r.initial i) (r.logs i)
def backing (f : Tree) (a horizon : Slot) (i : Id) :=
  protectedAt f a horizon (r.initial i)
def roots (f : Tree) (a : Slot) (i : Id) := rooted f a (r.initial i)

def Optimistic (f : Tree) (a now : Slot) : Prop := Confirmed c (r.backing f a now)
def Rooted (f : Tree) (a : Slot) : Prop := Confirmed c (r.roots f a)

theorem charge {f : Tree} {a : Slot} (off : f.conflict a b = true)
    (i : Id) (hi : i ∈ c.ids) (ha : r.backing f a b i = true) (hb : r.signed i = true) :
    r.guilty f i = true :=
  conflict_breaches (r.bounded i hi) ha off (r.through i hi) (by simpa [signed] using hb)

/-- A rooted supermajority is protected at every later horizon. -/
theorem rooted_safety {f : Tree} {a : Slot} (off : f.conflict a b = true)
    (ha : r.Rooted f a) (hb : Confirmed c r.signed) :
    c.total ≤ 3 * c.stake (r.guilty f) := by
  apply third_accountability ha hb
  intro i hi hr
  apply r.charge off i hi
  exact Bool.or_eq_true_iff.mpr (.inl hr)

/-- Optimistic support still locked through the competing slot. -/
theorem live_safety {f : Tree} {a : Slot} (off : f.conflict a b = true)
    (ha : r.Optimistic f a b) (hb : Confirmed c r.signed) :
    c.total ≤ 3 * c.stake (r.guilty f) :=
  third_accountability ha hb (r.charge off)

/-- Fresh optimistic confirmation protects the next two slots even when all
supporting votes have the minimum count. No separate live-quorum premise. -/
theorem fresh_safety {f : Tree} {a now : Slot} (off : f.conflict a b = true)
    (wf : ∀ i ∈ c.ids, Well f (r.initial i)) (near : b ≤ a + 2)
    (ha : r.Optimistic f a now) (hb : Confirmed c r.signed) :
    c.total ≤ 3 * c.stake (r.guilty f) := by
  apply third_accountability ha hb
  intro i hi support
  apply r.charge off i hi
  simp only [backing, protectedAt, Bool.or_eq_true, List.any_eq_true,
    Bool.and_eq_true, decide_eq_true_eq] at support ⊢
  rcases support with root | ⟨v, hv, anc, _⟩
  · exact .inl root
  have dur : 2 ≤ v.duration :=
    Nat.pow_le_pow_right (by decide : 2 > 0) ((wf i hi).counts v hv).1
  exact .inr ⟨v, hv, anc, Nat.le_trans near (Nat.add_le_add (f.time anc) dur)⟩

theorem no_conflicting_confirmation {f : Tree} {a : Slot} (off : f.conflict a b = true)
    (ha : r.Rooted f a ∨ r.Optimistic f a b)
    (honest : 3 * c.stake (r.guilty f) < c.total) : ¬ Confirmed c r.signed := by
  intro hb
  apply Nat.not_le_of_lt honest
  exact ha.elim (fun h => r.rooted_safety off h hb) (fun h => r.live_safety off h hb)

/-- Initial supporters whose original commitments fall short of the horizon. -/
def lapse (f : Tree) (a now : Slot) (i : Id) : Bool :=
  r.backing f a now i && !r.backing f a b i

/-- Unconditional bound when some optimistic locks may have expired.
The disjunction counts an ID just once, even if both conditions hold. -/
theorem optimistic_accountability {f : Tree} {a now : Slot} (off : f.conflict a b = true)
    (ha : r.Optimistic f a now) (hb : Confirmed c r.signed) :
    c.total ≤ 3 * c.stake (fun i => r.guilty f i || r.lapse f a now i) := by
  apply third_accountability ha hb
  intro i hi ha' hb'
  by_cases live : r.backing f a b i = true
  · simp [r.charge off i hi live hb']
  · simp [lapse, ha', live]

/-- Under a live quorum, a switch away from a needs at least 7/150 offending stake.
Evidence must come from the signed histories. -/
theorem switch_safety {f : Tree} {a next : Slot} {e : Evidence}
    (ha : r.Optimistic f a b) (sw : SwitchProof c (alternative f a next e))
    (auth : ∀ i ∈ c.ids, ∀ x, e i = some x → x ∈ r.logs i) :
    7 * c.total ≤ 150 * c.stake (r.guilty f) := by
  apply switch_overlap ha sw
  intro i hi live proof
  unfold alternative at proof
  split at proof
  · contradiction
  · rename_i x he
    exact conflict_breaches (r.bounded i hi) live (Bool.and_eq_true_iff.mp proof).2
      (r.through i hi) (auth i hi x he)

end Replay
end Tower
