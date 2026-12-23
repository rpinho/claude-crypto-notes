import HotStuff.Execution

namespace HotStuff.Examples
open Block Frame

def four : Committee := ⟨[0,1,2,3], by decide, fun _ => 1, by decide⟩
def active : Group := fun i => decide (i < 3)
def empty : Log := fun _ => []
def clock : Pacemaker := ⟨2, 1, fun v => v % 4⟩

theorem fair_rotation : clock.Fair four active := by
  intro n
  refine ⟨4 * n, by omega, ?_, ?_, ?_⟩ <;>
    simp [Pacemaker.Eligible, clock, four, active] <;> omega

theorem empty_honest : Honest four empty active := fun _ _ _ => .start

theorem active_quorum : four.Quorum active := by
  unfold Committee.Quorum
  decide

def initial := recover four empty active
def sample := run clock four active initial 1 id 6
def first := node genesis 4 4
def second := node first 5 5
def third := node second 6 6

/-- Views 1–3 time out. Views 4–6 succeed with three unit-stake signers. -/
theorem four_validator_witness :
    four.total = 4 ∧ four.mass active = 3 ∧ 3 * four.mass (fun i => !active i) < four.total ∧
    sample.log 0 = [third, second, first] ∧ sample.log 3 = [] ∧
    Honest four sample.log active ∧ (state (sample.log 0)).lockedQC = first ∧
    ThreeChain four sample.log third ∧ Committed four sample.log first := by
  have ok : Ready four active initial 1 := recovery empty_honest (by decide)
  have valid := (run_valid ok active_quorum clock id 6).1.honest
  have chain := (consecutive (p := clock) ok active_quorum id 3
    (by decide) (by decide) (by decide)).1
  exact ⟨rfl, rfl, by decide, rfl, rfl, valid, rfl, chain, third, chain, .refl _⟩

/- Exactly one third of the weight can break safety with no double votes.
Validators 0 and 3 sign separate branches. Validators 1 and 2 sign both. -/
def weighted : Committee := ⟨[0,1,2,3], by decide,
  fun i => if i = 0 ∨ i = 3 then 2 else 1, by decide⟩
def correct : Group := fun i => decide (i = 0 ∨ i = 3)
def a := node genesis 1 10
def a₂ := node a 2 11
def a₃ := node a₂ 3 12
def b := node genesis 4 20
def b₂ := node b 5 21
def b₃ := node b₂ 6 22

def forkLog : Log := fun i =>
  if i = 0 then [a₃, a₂, a]
  else if i = 3 then [b₃, b₂, b]
  else [b₃, b₂, b, a₃, a₂, a]

theorem left_chain : ThreeChain weighted forkLog a₃ := by
  refine ⟨.node (.node (.node .genesis ?_ ?_) ?_ ?_) ?_ ?_, rfl, rfl, by decide⟩ <;>
    (first | decide | unfold QC Committee.Quorum; decide)

theorem right_chain : ThreeChain weighted forkLog b₃ := by
  refine ⟨.node (.node (.node .genesis ?_ ?_) ?_ ?_) ?_ ?_, rfl, rfl, by decide⟩ <;>
    (first | decide | unfold QC Committee.Quorum; decide)

private theorem branch_votes {c : Committee} {L : Log} {v w u d e f : Nat}
    (cert : Certified c L (node (node (node genesis v d) w e) u f)) :
    Legal c L [node (node (node genesis v d) w e) u f, node (node genesis v d) w e,
      node genesis v d] := by
  have h₁ := cert.parent.parent.older (by simp [parent])
  have h₂ := cert.parent.older (by simp [parent])
  have h₃ := cert.older (by simp)
  exact .vote (.vote (.vote .start ⟨.genesis, h₁, h₁, .inl (root _)⟩)
    ⟨cert.parent.parent, h₂, h₂, .inl (root _)⟩) ⟨cert.parent, h₃, h₃, .inl (root _)⟩

theorem fork_honest : Honest weighted forkLog correct := by
  intro i _ hg
  simp only [correct, decide_eq_true_eq] at hg
  rcases hg with rfl | rfl
  · exact branch_votes left_chain.certified
  · exact branch_votes right_chain.certified

theorem disjoint_views (i : Voter) (x y : Block) (hx : x ∈ forkLog i)
    (hy : y ∈ forkLog i) : ¬DoubleVote x y := by
  have sub (z : Block) (hz : z ∈ forkLog i) : z ∈ [b₃, b₂, b, a₃, a₂, a] := by
    unfold forkLog at hz
    split at hz
    · simp at hz ⊢; grind
    · split at hz
      · simp at hz ⊢; grind
      · exact hz
  have mx := sub x hx
  have my := sub y hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mx my
  rcases mx with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases my with rfl | rfl | rfl | rfl | rfl | rfl <;> unfold DoubleVote <;> decide

theorem exact_third_fork :
    Honest weighted forkLog correct ∧ weighted.Quorum correct ∧
    Committed weighted forkLog a ∧ Committed weighted forkLog b ∧ Conflict a b ∧
    Backslide a₃ b ∧ 3 * weighted.mass (common forkLog a₃ b) = weighted.total ∧
    3 * weighted.mass (fun i => !correct i) = weighted.total ∧
    ∀ i x y, x ∈ forkLog i → y ∈ forkLog i → ¬DoubleVote x y := by
  refine ⟨fork_honest, by unfold Committee.Quorum; decide, ⟨a₃, left_chain, .refl _⟩,
    ⟨b₃, right_chain, .refl _⟩, ?_, by unfold Backslide; decide, rfl, rfl, disjoint_views⟩
  unfold Conflict a b
  constructor <;> intro h <;> cases h with
    | step h => cases h

/-- A second fork has the same views on both branches. It satisfies the
additional signer restriction in double_vote_safety. -/
def z := node genesis 1 40
def z₂ := node z 2 41
def z₃ := node z₂ 3 42
def parallelLog : Log := fun i =>
  if i = 0 then [a₃, a₂, a]
  else if i = 3 then [z₃, z₂, z]
  else [z₃, z₂, z, a₃, a₂, a]

theorem same_view_witness :
    Honest four parallelLog correct ∧ LockFloor four parallelLog (fun _ => false) ∧
    Committed four parallelLog a ∧ Committed four parallelLog z ∧ Conflict a z ∧
    DoubleVote a z ∧ four.mass (common parallelLog a z) = 2 := by
  have left : ThreeChain four parallelLog a₃ := by
    refine ⟨.node (.node (.node .genesis ?_ ?_) ?_ ?_) ?_ ?_, rfl, rfl, by decide⟩ <;>
      (first | decide | unfold QC Committee.Quorum; decide)
  have right : ThreeChain four parallelLog z₃ := by
    refine ⟨.node (.node (.node .genesis ?_ ?_) ?_ ?_) ?_ ?_, rfl, rfl, by decide⟩ <;>
      (first | decide | unfold QC Committee.Quorum; decide)
  have double : DoubleVote a z := by unfold DoubleVote; decide
  have clash := Evidence.conflict (.inl double) left.certified.parent.parent
    right.certified.parent.parent
  refine ⟨?_, ?_, ⟨a₃, left, .refl _⟩, ⟨z₃, right, .refl _⟩, clash, double, rfl⟩
  · intro i _ hg
    simp only [correct, decide_eq_true_eq] at hg
    rcases hg with rfl | rfl
    · exact branch_votes left.certified
    · exact branch_votes right.certified
  · unfold LockFloor
    decide

end HotStuff.Examples
