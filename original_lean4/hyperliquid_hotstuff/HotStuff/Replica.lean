import HotStuff.Model

namespace HotStuff
open Block

def newer (a b : Block) := if a.view < b.view then b else a

theorem newer_view (a b : Block) : (newer a b).view = max a.view b.view := by
  unfold newer
  split <;> omega

structure Replica where
  last : Nat
  lockedQC : Block
  highQC : Block

/-- Replay the local vote history. Each vote sees both its parent and grandparent QCs. -/
def state : List Block → Replica
  | [] => ⟨0, genesis, genesis⟩
  | b :: bs =>
    let s := state bs
    ⟨b.view, newer s.lockedQC b.grand, newer s.highQC b.parent⟩

def SafeNode (s : Replica) (b : Block) :=
  b.parent.Extends s.lockedQC ∨ s.lockedQC.view < b.parent.view

structure CanVote (c : Committee) (L : Log) (s : Replica) (b : Block) : Prop where
  justify : Certified c L b.parent
  valid : b.parent.view < b.view
  fresh : s.last < b.view
  safe : SafeNode s b

/-- Local validation against the available authenticated record. -/
inductive Legal (c : Committee) (L : Log) : List Block → Prop
  | start : Legal c L []
  | vote {bs b} : Legal c L bs → CanVote c L (state bs) b → Legal c L (b :: bs)

def Honest (c : Committee) (L : Log) (good : Group) :=
  ∀ i ∈ c.members, good i → Legal c L (L i)

theorem lockedQC_monotone (more bs : List Block) :
    (state bs).lockedQC.view ≤ (state (more ++ bs)).lockedQC.view := by
  induction more with
  | nil => exact Nat.le_refl _
  | cons b more ih =>
    simp only [List.cons_append, state, newer_view]
    exact Nat.le_trans ih (Nat.le_max_left ..)

variable {c : Committee} {L : Log} {bs : List Block} {x y : Block}

theorem Legal.bounds (h : Legal c L bs) (hx : x ∈ bs) :
    x.view ≤ (state bs).last ∧ x.grand.view ≤ (state bs).lockedQC.view := by
  induction h with
  | start => contradiction
  | @vote tail b _ ok ih =>
    simp only [state, newer_view]
    rcases List.mem_cons.mp hx with rfl | hm
    · exact ⟨Nat.le_refl _, Nat.le_max_right ..⟩
    · have := ih hm
      have := ok.fresh
      omega

theorem CanVote.lock_bound {s : Replica} (ok : CanVote c L s y) :
    s.lockedQC.view ≤ y.parent.view := by
  rcases ok.safe with h | h
  · exact ok.justify.ancestor_view h
  · exact Nat.le_of_lt h

/-- The first alternative is double voting. The second is signed evidence of
voting below a lock implied by a previous vote, even across skipped views. -/
def DoubleVote (x y : Block) := x.view = y.view ∧ x ≠ y
def Backslide (x y : Block) := x.view < y.view ∧ y.parent.view < x.grand.view
def Evidence (x y : Block) := DoubleVote x y ∨ Backslide x y

theorem Legal.no_evidence (h : Legal c L bs) (hx : x ∈ bs) (hy : y ∈ bs) :
    ¬Evidence x y := by
  induction h with
  | start => contradiction
  | @vote tail b ht ok ih =>
    unfold Evidence DoubleVote Backslide
    have hf := ok.fresh
    have hl := ok.lock_bound
    rcases List.mem_cons.mp hx with rfl | mx <;> rcases List.mem_cons.mp hy with rfl | my
    · simp
    · have := ht.bounds my
      omega
    · have := ht.bounds mx
      omega
    · exact ih mx my

end HotStuff
