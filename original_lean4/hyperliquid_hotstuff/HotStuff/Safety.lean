import HotStuff.Replica

namespace HotStuff
open Block

variable {c : Committee} {L : Log} {a b t u x y : Block} {good : Group}

def Exhibit (c : Committee) (L : Log) :=
  ∃ x y, QC c L x ∧ QC c L y ∧ Conflict x y ∧ Evidence x y

theorem Block.toParent (b : Block) : b.Extends b.parent := by
  cases b with
  | genesis => exact .refl _
  | node => exact .step (.refl _)

theorem Certified.strict {x y : Block} (hx : Certified c L x) (ext : x.Extends y)
    (ne : x ≠ y) : y.view ≤ x.parent.view ∧ y.view < x.view := by
  cases ext with
  | refl => contradiction
  | step h =>
    have le := hx.parent.ancestor_view h
    exact ⟨le, Nat.lt_of_le_of_lt le (hx.older (by simp))⟩

theorem Evidence.conflict (e : Evidence x y) (hx : Certified c L x)
    (hy : Certified c L y) : Conflict x y := by
  rcases e with ⟨same, ne⟩ | ⟨lt, low⟩
  · exact ⟨fun h => Nat.ne_of_lt (hx.strict h ne).2 same.symm,
      fun h => Nat.ne_of_lt (hy.strict h (Ne.symm ne)).2 same⟩
  · have le : x.grand.view ≤ x.view := hx.ancestor_view (x.toParent.trans x.parent.toParent)
    refine ⟨fun h => Nat.not_le_of_lt lt (hx.ancestor_view h), ?_⟩
    intro h
    have := (hy.strict h (by intro he; rw [he] at lt; omega)).1
    omega

private theorem matchView (hx : Certified c L x) (hy : Certified c L y)
    (h : x.view = y.view) (pos : 0 < x.view) : x = y ∨ Exhibit c L := by
  by_cases he : x = y
  · exact .inl he
  have nx : x ≠ genesis := by intro e; simp [e, view] at pos
  have ny : y ≠ genesis := by intro e; rw [h, e] at pos; exact Nat.lt_irrefl 0 pos
  have e : Evidence x y := .inl ⟨h, he⟩
  exact .inr ⟨x, y, hx.votes nx, hy.votes ny, e.conflict hx hy, e⟩

/-- Walk down the competing certified branch. The first edge crossing below
the committed view supplies evidence unless a same-view fork was found. -/
theorem ThreeChain.barrier (ht : ThreeChain c L t) (hx : Certified c L x)
    (later : t.grand.view ≤ x.view) : x.Extends t.grand ∨ Exhibit c L := by
  have hg : Certified c L t.grand := ht.certified.parent.parent
  have pos := hg.older ht.real
  have h₁ := ht.middle
  have h₂ := ht.last
  induction hx with
  | genesis => exact False.elim (Nat.not_lt_zero _ (Nat.lt_of_lt_of_le pos later))
  | @node p v d hp _ hq ih =>
    let z := node p v d
    have hz : Certified c L z := .node hp (by assumption) hq
    change t.grand.view ≤ z.view at later
    by_cases h : t.grand.view = z.view
    · rcases matchView hg hz h (by omega) with e | bad
      · exact .inl (e ▸ Extends.refl _)
      · exact .inr bad
    by_cases k : t.parent.view = z.view
    · rcases matchView ht.certified.parent hz k (by omega) with e | bad
      · exact .inl (show z.Extends t.grand from e ▸ t.parent.toParent)
      · exact .inr bad
    by_cases m : t.view = z.view
    · rcases matchView ht.certified hz m (by omega) with e | bad
      · have ext : t.Extends t.grand := t.toParent.trans t.parent.toParent
        exact .inl (show z.Extends t.grand from e ▸ ext)
      · exact .inr bad
    by_cases old : p.view < t.grand.view
    · have nt : t ≠ genesis := by intro e; simp [e, parent, view] at h₂
      have e : Evidence t z := .inr ⟨by omega, old⟩
      exact .inr ⟨t, z, ht.certified.votes nt, hq, e.conflict ht.certified hz, e⟩
    · exact (ih (by omega)).imp_left Extends.step

theorem conflict_exhibit (ha : Committed c L a) (hb : Committed c L b)
    (fork : Conflict a b) : Exhibit c L := by
  obtain ⟨t, ht, ta⟩ := ha
  obtain ⟨u, hu, ub⟩ := hb
  rcases Nat.le_total t.grand.view u.grand.view with h | h
  · rcases ht.barrier (x := u.grand) hu.certified.parent.parent h with ext | bad
    · exact False.elim ((comparable (ext.trans ta) ub).elim fork.1 fork.2)
    · exact bad
  · rcases hu.barrier (x := t.grand) ht.certified.parent.parent h with ext | bad
    · exact False.elim ((comparable ta (ext.trans ub)).elim fork.1 fork.2)
    · exact bad

def common (L : Log) (x y : Block) : Group := fun i => signers L x i && signers L y i

/-- A single pair of signed blocks identifies the entire lower bound. -/
theorem accountable_safety (honest : Honest c L good) (ha : Committed c L a)
    (hb : Committed c L b) (fork : Conflict a b) :
    ∃ x y, QC c L x ∧ QC c L y ∧ Conflict x y ∧ Evidence x y ∧
      c.total ≤ 3 * c.mass (common L x y) ∧
      ∀ i ∈ c.members, common L x y i → good i = false := by
  obtain ⟨x, y, qx, qy, clash, e⟩ := conflict_exhibit ha hb fork
  refine ⟨x, y, qx, qy, clash, e, Committee.intersection qx qy, ?_⟩
  intro i hi h
  simp only [common, signers, Bool.and_eq_true, decide_eq_true_eq] at h
  cases g : good i with
  | false => rfl
  | true => exact False.elim ((honest i hi g).no_evidence h.1 h.2 e)

theorem byzantine_lower_bound (honest : Honest c L good) (ha : Committed c L a)
    (hb : Committed c L b) (fork : Conflict a b) :
    c.total ≤ 3 * c.mass (fun i => !good i) := by
  obtain ⟨x, y, _, _, _, _, bound, bad⟩ := accountable_safety honest ha hb fork
  have sub : c.mass (common L x y) ≤ c.mass (fun i => !good i) :=
    Committee.mono fun i hi h => by simp [bad i hi h]
  omega

theorem safety (honest : Honest c L good)
    (few : 3 * c.mass (fun i => !good i) < c.total)
    (ha : Committed c L a) (hb : Committed c L b) : ¬Conflict a b :=
  fun fork => Nat.not_le_of_lt few (byzantine_lower_bound honest ha hb fork)

/-- A separate signer restriction sufficient for same-view attribution.
Even faulty signers outside the exceptional set must respect this lock floor. -/
def LockFloor (c : Committee) (L : Log) (exceptions : Group) :=
  ∀ i ∈ c.members, exceptions i = false →
    ∀ x ∈ L i, ∀ y ∈ L i, x.view < y.view → x.grand.view ≤ y.parent.view

theorem double_vote_safety (honest : Honest c L good) {exceptions : Group}
    (guard : LockFloor c L exceptions) (small : 3 * c.mass exceptions < c.total)
    (ha : Committed c L a) (hb : Committed c L b) (fork : Conflict a b) :
    ∃ x y, DoubleVote x y ∧ c.total ≤ 3 * c.mass (common L x y) ∧
      ∀ i ∈ c.members, common L x y i → good i = false := by
  obtain ⟨x, y, _, _, _, e, bound, bad⟩ := accountable_safety honest ha hb fork
  refine ⟨x, y, e.resolve_right ?_, bound, bad⟩
  intro back
  have sub : c.mass (common L x y) ≤ c.mass exceptions := by
    apply Committee.mono
    intro i hi both
    simp only [common, signers, Bool.and_eq_true, decide_eq_true_eq] at both
    cases he : exceptions i with
    | true => rfl
    | false =>
      have le := guard i hi he x both.1 y both.2 back.1
      exact False.elim (Nat.not_le_of_lt back.2 le)
  omega

end HotStuff
