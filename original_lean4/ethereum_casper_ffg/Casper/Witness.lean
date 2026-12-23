import Casper.Safety
import Casper.Liveness

/-! Two quorums meet in just one signer. The left chain uses epochs 0,1,2
and the right chain uses 0,3,4. There are no repeated target epochs. -/
namespace Casper.Example

inductive Validator where
  | alice | bob | carol
  deriving DecidableEq

open Validator

def three : Committee Validator where
  members := [alice, bob, carol]
  unique := by decide
  weight := fun _ => 1
  positive := by simp [mass]

def honest (v : Validator) := v ≠ bob

def left : Checkpoint := [0]
def right : Checkpoint := [1, 0, 0]
def p : Vote := ⟨genesis, left⟩
def q : Vote := ⟨left, [0, 0]⟩
def r : Vote := ⟨genesis, right⟩
def u : Vote := ⟨right, [1, 0, 0, 0]⟩

def history : History Validator := fun v x =>
  (v ≠ carol ∧ (x = p ∨ x = q)) ∨ (v ≠ alice ∧ (x = r ∨ x = u))

theorem weights : three.total = 3 ∧ three.stake honest = 2 := by
  simp [Committee.total, Committee.stake, three, mass, honest]

theorem links : Link three history genesis left ∧ Link three history left q.tgt ∧
    Link three history genesis right ∧ Link three history right u.tgt := by
  have l : Quorum three (fun v => v ≠ carol) := by
    simp [Quorum, Committee.total, Committee.stake, three, mass]
  have h : Quorum three (fun v => v ≠ alice) := by
    simp [Quorum, Committee.total, Committee.stake, three, mass]
  refine ⟨⟨⟨List.nil_prefix, by decide⟩, quorum_mono l (fun _ hv => .inl ⟨hv, .inl rfl⟩)⟩,
    ⟨⟨List.prefix_append left [0], by decide⟩, quorum_mono l (fun _ hv => .inl ⟨hv, .inr rfl⟩)⟩,
    ⟨⟨List.nil_prefix, by decide⟩, quorum_mono h (fun _ hv => .inr ⟨hv, .inl rfl⟩)⟩,
    ⟨⟨List.prefix_append right [0], by decide⟩, quorum_mono h (fun _ hv => .inr ⟨hv, .inr rfl⟩)⟩⟩

theorem offenders (v : Validator) : Slashable history v ↔ v = bob := by
  constructor
  · rintro ⟨x, y, hx, hy, bad⟩
    cases v with
    | bob => rfl
    | alice | carol =>
      simp [history] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
        simp [DoubleVote, SurroundVote, p, q, r, u, epoch, left, right, genesis] at bad
  · rintro rfl
    exact ⟨r, q, .inr ⟨by decide, .inl rfl⟩, .inl ⟨by decide, .inr rfl⟩,
      .inr ⟨by decide, by decide, by decide⟩⟩

/-- The safety premise is attainable, with equality in the one-third bound. -/
theorem tight_safety :
    Conflict left right ∧ Finalized three history left ∧ Finalized three history right ∧
    three.total = 3 ∧ three.stake (Slashable history) = 1 := by
  obtain ⟨lp, lq, lr, lu⟩ := links
  refine ⟨?_, .inr ⟨.step .root lp, _, lq, rfl⟩,
    .inr ⟨.step .root lr, _, lu, rfl⟩, weights.1, ?_⟩
  · unfold Conflict Ancestor
    decide
  · simp [Committee.stake, three, mass, offenders]

theorem start : ValidState three history honest 4 ∧ Nondeadlocked three history honest ∧
    Quorum three honest := by
  obtain ⟨lp, lq, lr, lu⟩ := links
  refine ⟨⟨?_, ?_, fun v hv bad => hv ((offenders v).mp bad), ?_⟩,
    nondeadlocked_of_justified_sources ?_, ?_⟩
  · rintro v x (⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩) <;> decide
  · rintro v _ x (⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩)
    · exact lp.1
    · exact lq.1
    · exact lr.1
    · exact lu.1
  · intro v _
    cases v <;> simp [three]
  · rintro v _ x (⟨_, rfl | rfl⟩ | ⟨_, rfl | rfl⟩)
    · exact .root
    · exact .step .root lp
    · exact .root
    · exact .step .root lr
  · simp [Quorum, weights.1, weights.2]

/-- After conflicting finality, Alice and Carol alone can still finalize
a fresh checkpoint. Their combined stake meets the threshold exactly. -/
theorem non_vacuity :
    three.total = 3 ∧ three.stake honest = 2 ∧
    ValidState three history honest 4 ∧ Nondeadlocked three history honest ∧
    Quorum three honest ∧
    ∃ b k, epoch b = 5 ∧ ¬ Justified three history b ∧ Finalized three k b ∧
      (∀ v x, history v x → k v x) ∧ (∀ v, honest v → ¬ Slashable k v) := by
  obtain ⟨s, nd, hq⟩ := start
  obtain ⟨_, b, _, _, k, _, eb, _, _, _, fresh, fin, inc, clean⟩ :=
    plausible_liveness s nd hq
  exact ⟨weights.1, weights.2, s, nd, hq, b, k, eb, fresh, fin, inc, clean⟩

end Casper.Example
