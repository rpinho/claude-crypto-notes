import Casper.Model

namespace Casper
variable {V : Type} {C : Committee V} {h : History V}
variable {a b x y : Checkpoint}

/-- Every common signer is accountable for the two links. -/
theorem link_evidence (p : Link C h a b) (q : Link C h x y)
    (bad : DoubleVote ⟨a, b⟩ ⟨x, y⟩ ∨ SurroundVote ⟨a, b⟩ ⟨x, y⟩) :
    C.total ≤ 3 * C.stake (Slashable h) :=
  quorum_overlap p.2 q.2 (fun _ hp hq => ⟨_, _, hp, hq, bad⟩)

/-- Below the fault threshold, justified checkpoints at the same epoch coincide. -/
theorem justified_unique (low : 3 * C.stake (Slashable h) < C.total)
    (ja : Justified C h a) (jb : Justified C h b) (same : epoch a = epoch b) :
    a = b := by
  cases ja with
  | root => exact List.IsPrefix.eq_of_length List.nil_prefix same
  | @step s a _ p =>
    cases jb with
    | root => exact (List.IsPrefix.eq_of_length List.nil_prefix same.symm).symm
    | @step t b _ q =>
      by_cases ne : a = b
      · exact ne
      have dv : DoubleVote ⟨s, a⟩ ⟨t, b⟩ :=
        ⟨fun e => ne (congrArg Vote.tgt e), same⟩
      exact False.elim (Nat.not_le_of_lt low (link_evidence p q (.inl dv)))

/-- A justified chain cannot jump over a finalized edge. Hitting either
endpoint's epoch forces equality. Skipping both would surround the edge. -/
theorem finalized_ancestor (low : 3 * C.stake (Slashable h) < C.total)
    (fa : Finalized C h a) (jb : Justified C h b) (le : epoch a ≤ epoch b) :
    Ancestor a b := by
  rcases fa with rfl | ⟨ja, child, edge, next⟩
  · exact List.nil_prefix
  have jc := Justified.step ja edge
  induction jb with
  | root =>
    have eq := justified_unique low ja .root
      (Nat.le_antisymm le (Nat.zero_le _))
    rw [eq]
    exact List.prefix_rfl
  | @step s t js link ih =>
    by_cases hit : epoch a = epoch t
    · rw [justified_unique low ja (.step js link) hit]
      exact List.prefix_rfl
    by_cases hitChild : epoch child = epoch t
    · rw [← justified_unique low jc (.step js link) hitChild]
      exact edge.1.1
    by_cases earlier : epoch a ≤ epoch s
    · exact List.IsPrefix.trans (ih earlier) link.1.1
    have surrounds : SurroundVote ⟨s, t⟩ ⟨a, child⟩ :=
      ⟨Nat.lt_of_not_ge earlier, edge.1.2, by change epoch child < epoch t; omega⟩
    exact False.elim (Nat.not_le_of_lt low (link_evidence link edge (.inr surrounds)))

/-- Accountable safety for arbitrary histories, including Byzantine votes. -/
theorem accountable_safety (fa : Finalized C h a) (fb : Finalized C h b)
    (fork : Conflict a b) : C.total ≤ 3 * C.stake (Slashable h) := by
  apply Nat.le_of_not_gt
  intro low
  rcases Nat.le_total (epoch a) (epoch b) with le | le
  · exact fork.1 (finalized_ancestor low fa fb.justified le)
  · exact fork.2 (finalized_ancestor low fb fa.justified le)

end Casper
