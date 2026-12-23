import Tower.Invariants

namespace Tower

/-- The horizon is fixed for the whole replay. A descendant protects its ancestors. -/
def rooted (f : Tree) (a : Slot) (t : State) : Bool :=
  t.roots.any (fun r => f.below a r)

def protectedAt (f : Tree) (a horizon : Slot) (t : State) : Bool :=
  rooted f a t || t.votes.any (fun v => f.below a v.slot && decide (horizon ≤ v.deadline))

theorem root_persists {f a s t} (h : rooted f a t = true) :
    rooted f a (advance t s) = true := by
  simp only [rooted, advance] at *
  split <;> simp [h]

theorem advance_bound (t : State) (s : Slot) : (advance t s).votes.length ≤ capacity := by
  simp [advance, retained, capacity, Nat.min_le_left]

theorem reinforce_mem {v : Vote} {vs : Stack} (hv : v ∈ vs) (d : Nat) :
    ∃ w ∈ reinforce d vs, w.slot = v.slot ∧ v.deadline ≤ w.deadline := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp hv
  refine ⟨v.bump (d+i), List.mem_of_getElem? (i := i) ?_,
    (bump_growth v _).1, (bump_growth v _).2.1⟩
  rw [reinforce_index, List.getElem?_eq_getElem hi, eq]
  rfl

/-- Every live vote is either retained with at least as long a lock, or rooted. -/
theorem protection_persists {f a b t s} (cap : t.votes.length ≤ capacity)
    (h : protectedAt f a b t = true) (hs : s ≤ b) :
    protectedAt f a b (advance t s) = true := by
  simp only [protectedAt, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  rcases h with hr | ⟨v, hv, ha, hb⟩
  · exact Or.inl (root_persists hr)
  have live := pop_live hv (Nat.le_trans hs hb)
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp live
  by_cases small : i < capacity - 1
  · have mem : v ∈ retained t s := by
      unfold retained
      apply List.mem_iff_getElem.mpr
      refine ⟨i, by rw [List.length_take]; omega, ?_⟩
      simpa using eq
    obtain ⟨w, hw, same, grow⟩ := reinforce_mem mem 2
    exact Or.inr ⟨w, List.mem_cons_of_mem _ hw, same.symm ▸ ha, Nat.le_trans hb grow⟩
  · have bound := (pop_sub s t.votes).length_le
    have idx : i = capacity - 1 := by omega
    subst i
    have ho : (pop s t.votes)[capacity-1]? = some v :=
      (List.getElem?_eq_getElem hi).trans (congrArg some eq)
    left
    simp [rooted, advance, ho, ha]

theorem respects_protection {f a b t s} (h : protectedAt f a b t = true)
    (hs : s ≤ b) (ok : lockOK f t s = true) : f.below a s = true := by
  simp only [lockOK, Bool.and_eq_true, List.all_eq_true] at ok
  simp only [protectedAt, rooted, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with ⟨r, hr, ha⟩ | ⟨v, hv, ha, hb⟩
  · exact f.trans ha (ok.1 r hr)
  · exact f.trans ha (ok.2 v (pop_live hv (Nat.le_trans hs hb)))

/-- Detect a signed vote against a root or a lock surviving the pop loop.
Order and switch evidence are deliberately separate from this offense. -/
def breach (f : Tree) (t : State) : List Slot → Bool
  | [] => false
  | s :: xs => !lockOK f t s || breach f (advance t s) xs

theorem valid_run_clean {f c t xs u} (h : run f c t xs = some u) :
    breach f t (xs.map Prod.fst) = false := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨s,e⟩ := x
    rw [run, Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, rest⟩ := h
    obtain ⟨_, ok, _, rfl⟩ := step_spec hv
    simp [breach, ok, ih rest]

theorem conflict_breaches {f : Tree} {t : State} {a b target : Slot} {xs : List Slot}
    (cap : t.votes.length ≤ capacity) (h : protectedAt f a b t = true)
    (off : f.conflict a target = true) (through : ∀ s ∈ xs, s ≤ b) (signed : target ∈ xs) :
    breach f t xs = true := by
  induction xs generalizing t with
  | nil => contradiction
  | cons s xs ih =>
    have hs := through s (by simp)
    by_cases ok : lockOK f t s = true
    · rcases List.mem_cons.mp signed with rfl | mem
      · have anc := respects_protection h hs ok
        simp [Tree.conflict, anc] at off
      · have tail := ih (advance_bound t s) (protection_persists cap h hs)
          (fun x hx => through x (by simp [hx])) mem
        simp [breach, tail]
    · simp [breach, ok]

end Tower
