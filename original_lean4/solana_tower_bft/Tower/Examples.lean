import Tower.Safety

namespace Tower.Examples

/-- Genesis 0, a branch with 1 and very late slots, and another with 2..2^32-1. -/
def left (a : Slot) := decide (a = 1 ∨ 4294967296 ≤ a)
def forks : Tree where
  below a b := decide (a ≤ b ∧ (a = 0 ∨ left a = left b))
  refl := by simp
  trans := by
    intro a b c
    simp only [decide_eq_true_eq]
    rintro ⟨hab, ha⟩ ⟨hbc, hb⟩
    refine ⟨Nat.le_trans hab hbc, ?_⟩
    rcases ha with h | h
    · exact .inl h
    rcases hb with h' | h'
    · exact .inl (Nat.eq_zero_of_le_zero (h' ▸ hab))
    · exact .inr (h.trans h')
  time := by intro a b h; exact (of_decide_eq_true h).1
  chain := by
    intro a b c
    simp only [decide_eq_true_eq]
    rintro ⟨_, ha⟩ ⟨_, hb⟩ hab
    refine ⟨hab, ?_⟩
    rcases ha with h | h
    · exact .inl h
    rcases hb with h' | h'
    · exact .inl (Nat.eq_zero_of_le_zero (h' ▸ hab))
    · exact .inr (h.trans h'.symm)

def committee : Committee where
  ids := [0,1,2,3]
  unique := by decide
  power := fun i => if i = 0 then 7 else if i = 1 then 43 else 50
  positive := by decide

def blank : Evidence := fun _ => none

def trace (ss : List Slot) :=
  run forks committee empty (ss.map (fun s => (s, blank)))

theorem rebuild :
    trace [2,3,4] = some ⟨[⟨4,1⟩, ⟨3,2⟩, ⟨2,3⟩], []⟩ ∧
    trace [2,3,4,7] = some ⟨[⟨7,1⟩, ⟨3,2⟩, ⟨2,3⟩], []⟩ ∧
    trace [2,3,4,7,8] = some ⟨[⟨8,1⟩, ⟨7,2⟩, ⟨3,3⟩, ⟨2,4⟩], []⟩ := by decide

def full := trace (List.range' 2 32)

def rootSummary := full.map fun t =>
  (t.roots, t.votes.length, t.votes.head?, t.votes.getLast?)

/-- At 2^32 even the oldest remaining vote has expired. The root still blocks a switch. -/
theorem promotion :
    rootSummary = some ([2], 31, some ⟨33,1⟩, some ⟨3,31⟩) ∧
    (full.map fun t => pop 4294967296 t.votes) = some [] ∧
    (full.map fun t => lockOK forks t 4294967296) = some false := by decide

def first : State := ⟨[⟨1,1⟩], []⟩
def proof57 : Evidence := fun i => if i = 0 ∨ i = 3 then some 2 else none
def proof50 : Evidence := fun i => if i = 3 then some 2 else none

theorem switch_boundary :
    trace [1] = some first ∧
    committee.stake (alternative forks 1 4 proof57) = 57 ∧
    committee.stake (alternative forks 1 4 proof50) = 50 ∧
    step forks committee first 3 proof57 = none ∧
    step forks committee first 4 proof50 = none ∧
    step forks committee first 4 proof57 = some ⟨[⟨4,1⟩], []⟩ ∧
    step forks committee first 1 blank = none := by decide

def start (i : Id) := if i = 3 then empty else first

def early : Replay committee 2 where
  initial := start
  logs i := if i = 2 then [] else [2]
  bounded := by intro i _; unfold start; split <;> decide
  through := by intro i _; split <;> simp

theorem tight_third :
    forks.conflict 1 2 = true ∧ early.Optimistic forks 1 2 ∧
    Confirmed committee early.signed ∧
    3 * committee.stake (early.guilty forks) = committee.total := by
  unfold Replay.Optimistic Confirmed
  decide

/-- Evidence available at slot 2, before the legal switch at slot 4. -/
def seed : Replay committee 2 where
  initial := start
  logs i := if i = 0 ∨ i = 3 then [2] else []
  bounded := by intro i _; unfold start; split <;> decide
  through := by intro i _; split <;> simp

theorem tight_switch :
    seed.Optimistic forks 1 2 ∧ SwitchProof committee (alternative forks 1 4 proof57) ∧
    (∀ i ∈ committee.ids, ∀ x, proof57 i = some x → x ∈ seed.logs i) ∧
    150 * committee.stake (seed.guilty forks) = 7 * committee.total := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Replay.Optimistic Confirmed
    decide
  · unfold SwitchProof
    decide
  · intro i _ x
    simp only [proof57, seed]
    split <;> simp <;> grind
  · decide

/-- IDs 0 and 3 supply 57 units on slot 2. ID 1 waits through slot 3
and legally switches at 4. ID 2 stays silent. Only ID 0 broke a lock. -/
def late : Replay committee 4 where
  initial := start
  logs i := if i = 2 then [] else if i = 1 then [4] else [2,4]
  bounded := by intro i _; unfold start; split <;> decide
  through := by
    intro i _
    split
    · simp
    · split <;> simp

theorem evidence_signed : ∀ i ∈ committee.ids, ∀ x, proof57 i = some x → x ∈ late.logs i := by
  simp [committee, proof57, late]
  <;> intro i hi
  <;> rcases hi with rfl | rfl | rfl | rfl <;> simp

theorem expired_counterexample :
    forks.conflict 1 4 = true ∧ late.Optimistic forks 1 1 ∧
    Confirmed committee late.signed ∧
    ¬ late.Optimistic forks 1 4 ∧
    3 * committee.stake (late.guilty forks) < committee.total ∧
    committee.stake (late.guilty forks) = 7 ∧
    run forks committee (late.initial 1) [(4,proof57)] = some ⟨[⟨4,1⟩], []⟩ ∧
    run forks committee (late.initial 2) [] = some first ∧
    run forks committee (late.initial 3) [(2,blank),(4,blank)] =
        some ⟨[⟨4,1⟩, ⟨2,2⟩], []⟩ := by
  unfold Replay.Optimistic Confirmed
  decide

end Tower.Examples
