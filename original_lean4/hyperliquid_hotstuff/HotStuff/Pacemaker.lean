import HotStuff.Progress

namespace HotStuff
open Block

/-- Discrete common view clock. Timeouts grow by one tick per view. -/
structure Pacemaker where
  gst : Nat
  delay : Nat
  leader : Nat → Voter

namespace Pacemaker

def start : Nat → Nat
  | 0 => 0
  | v + 1 => start v + (v + 1)

/-- Time for new-view reports, proposal, votes and QC dissemination. -/
def Timely (p : Pacemaker) (v : Nat) :=
  p.gst ≤ start v ∧ start v + 4 * p.delay ≤ start (v + 1)

def Eligible (p : Pacemaker) (c : Committee) (good : Group) (v : Nat) :=
  p.leader v ∈ c.members ∧ good (p.leader v) = true

def Productive (p : Pacemaker) (c : Committee) (good : Group) (v : Nat) :=
  p.Timely v ∧ p.Eligible c good v

instance (p : Pacemaker) (c : Committee) (good : Group) (v : Nat) :
    Decidable (p.Productive c good v) := by
  unfold Productive Timely Eligible
  infer_instance

/-- A scheduling assumption only about leader identities. -/
def Fair (p : Pacemaker) (c : Committee) (good : Group) :=
  ∀ n, ∃ v, n ≤ v ∧ p.Eligible c good v ∧ p.Eligible c good (v+1) ∧
    p.Eligible c good (v+2)

theorem eventual (p : Pacemaker) (v : Nat) (h : max p.gst (4 * p.delay) ≤ v) :
    p.Timely v := by
  have bound : v ≤ start v := by
    induction v with
    | zero => exact Nat.le_refl _
    | succ v _ => rw [start]; omega
  unfold Timely
  rw [start]
  omega

theorem window {p : Pacemaker} {c : Committee} {good : Group} (fair : p.Fair c good)
    (n : Nat) : ∃ v, n ≤ v ∧ p.Productive c good v ∧ p.Productive c good (v+1) ∧
      p.Productive c good (v+2) := by
  obtain ⟨v, hv, h₁, h₂, h₃⟩ := fair (max n (max p.gst (4 * p.delay)))
  exact ⟨v, by omega, ⟨p.eventual _ (by omega), h₁⟩, ⟨p.eventual _ (by omega), h₂⟩,
    ⟨p.eventual _ (by omega), h₃⟩⟩

end Pacemaker

/-- The common proposal base is initially chosen by view change. After a
successful view, participants also know the just-disseminated tip QC. -/
structure Frame where
  log : Log
  base : Block

namespace Frame

variable {c : Committee} {good : Group} {p : Pacemaker} {s : Frame} {v : Nat}

def recover (c : Committee) (L : Log) (good : Group) : Frame := ⟨L, high c L good⟩

def proposal (s : Frame) (v d : Nat) := node s.base v d

structure Ready (c : Committee) (good : Group) (s : Frame) (v : Nat) : Prop where
  honest : Honest c s.log good
  cert : Certified c s.log s.base
  older : s.base.view < v
  enabled : ∀ i ∈ c.members, good i → ∀ d,
    CanVote c s.log (state (s.log i)) (s.proposal v d)

def frontier (L : Log) : List Voter → Nat
  | [] => 0
  | i :: is => max (state (L i)).last (frontier L is)

theorem recovery {L : Log} (h : Honest c L good)
    (fresh : frontier L (responders c good) < v) :
    Ready c good (recover c L good) v := by
  have bound (is : List Voter) (ok : ∀ i ∈ is, Legal c L (L i)) :
      (selectHigh L is).view ≤ frontier L is ∧
      ∀ i ∈ is, (state (L i)).last ≤ frontier L is := by
    induction is with
    | nil => exact ⟨Nat.le_refl _, by simp⟩
    | cons i is ih =>
      obtain ⟨prev, rest⟩ := ih fun j hj => ok j (by simp [hj])
      have hi := (ok i (by simp)).report.2.2.1
      simp only [selectHigh, newer_view, frontier]
      refine ⟨by omega, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact Nat.le_max_left ..
      · exact Nat.le_trans (rest j hj) (Nat.le_max_right ..)
  have ok : ∀ i ∈ responders c good, Legal c L (L i) := by
    intro i hi
    obtain ⟨mem, hg⟩ := List.mem_filter.mp hi
    exact h i mem hg
  obtain ⟨top, each⟩ := bound _ ok
  have older := Nat.lt_of_le_of_lt top fresh
  refine ⟨h, high_certified h, older, ?_⟩
  intro i hi hg d
  exact ⟨high_certified h, older, Nat.lt_of_le_of_lt (each i (List.mem_filter.mpr ⟨hi, hg⟩))
    fresh, safeNode_high h i hi hg v d⟩

/-- A conservative schedule. In unproductive views the pacemaker times out
with no new signatures. In productive views all honest votes are delivered. -/
def tick (p : Pacemaker) (c : Committee) (good : Group) (s : Frame) (v d : Nat) : Frame :=
  if p.Productive c good v then
    ⟨collect c s.log good (s.proposal v d), s.proposal v d⟩
  else s

theorem delivered (ok : Ready c good s v) (live : p.Productive c good v) (d : Nat) :
    Round c good s.log (s.proposal v d) (tick p c good s v d).log :=
  ⟨fun i hi hg => ok.enabled i hi hg d, by simp [tick, live]⟩

theorem advance (ok : Ready c good s v) (q : c.Quorum good) (p : Pacemaker) (d : Nat) :
    Ready c good (tick p c good s v d) (v+1) ∧
    Preserves s.log (tick p c good s v d).log ∧ (tick p c good s v d).base.Extends s.base := by
  by_cases live : p.Productive c good v
  · have r := delivered ok live d
    have cert : Certified c (tick p c good s v d).log (s.proposal v d) :=
      .node (ok.cert.persist r.keep) ok.older (r.qc q)
    have e : (tick p c good s v d).base = s.proposal v d := by simp [tick, live]
    refine ⟨⟨r.honest ok.honest, e.symm ▸ cert, by rw [e]; exact Nat.lt_succ_self _, ?_⟩,
      r.keep, by rw [e]; exact .step (.refl _)⟩
    intro i hi hg cmd
    unfold proposal
    rw [e]
    exact (r.next ok.honest cert cmd).enabled i hi hg
  · simp only [tick, live, ite_false]
    refine ⟨⟨ok.honest, ok.cert, Nat.lt_succ_of_lt ok.older, ?_⟩,
      fun _ _ h => h, .refl _⟩
    intro i hi hg cmd
    have old := ok.enabled i hi hg cmd
    exact ⟨ok.cert, Nat.lt_succ_of_lt ok.older, Nat.lt_succ_of_lt old.fresh, old.safe⟩

/-- Run exactly n views, beginning at view v. -/
def run (p : Pacemaker) (c : Committee) (good : Group) (s : Frame) (v : Nat)
    (cmd : Nat → Nat) : Nat → Frame
  | 0 => s
  | n+1 => tick p c good (run p c good s v cmd n) (v+n) (cmd (v+n))

theorem run_valid (ok : Ready c good s v) (q : c.Quorum good)
    (p : Pacemaker) (cmd : Nat → Nat) (n : Nat) :
    let f := run p c good s v cmd n
    Ready c good f (v+n) ∧ Preserves s.log f.log ∧ f.base.Extends s.base := by
  induction n with
  | zero => exact ⟨ok, fun _ _ h => h, .refl _⟩
  | succ n ih =>
    obtain ⟨prev, keep, ext⟩ := ih
    obtain ⟨next, keep', ext'⟩ := advance prev q p (cmd (v+n))
    exact ⟨next, keep.trans keep', ext'.trans ext⟩

end Frame
end HotStuff
