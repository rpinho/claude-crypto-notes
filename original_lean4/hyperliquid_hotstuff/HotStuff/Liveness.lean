import HotStuff.Pacemaker
import HotStuff.Safety

namespace HotStuff
open Block Frame

variable {c : Committee} {good : Group} {p : Pacemaker} {s : Frame} {v : Nat} {L : Log}

/-- No old QC reaches a fresh view. At least one honest participant would
already have had to sign it. -/
theorem old_qc_bound (ok : Ready c good s v) (q : c.Quorum good)
    {x : Block} (hx : QC c s.log x) : x.view < v := by
  by_cases h : ∃ i ∈ c.members, good i = true ∧ x ∈ s.log i
  · obtain ⟨i, hi, hg, mem⟩ := h
    exact Nat.lt_of_le_of_lt ((ok.honest i hi hg).bounds mem).1
      (ok.enabled i hi hg 0).fresh
  have empty : c.mass (fun i => good i && signers s.log x i) ≤ c.mass (fun _ => false) := by
    apply Committee.mono
    intro i hi both
    simp only [Bool.and_eq_true, signers, decide_eq_true_eq] at both
    exact False.elim (h ⟨i, hi, both⟩)
  have zero : c.mass (fun _ => false) = 0 := by
    unfold Committee.mass
    induction c.members with
    | nil => rfl
    | cons _ _ ih => simp [weight, ih]
  have pos : 0 < c.total := c.positive
  have := Committee.intersection q hx
  omega

theorem consecutive (ok : Ready c good s v) (q : c.Quorum good)
    (cmd : Nat → Nat) (n : Nat)
    (one : p.Productive c good (v+n)) (two : p.Productive c good (v+n+1))
    (three : p.Productive c good (v+n+2)) :
    let f := run p c good s v cmd (n+3)
    let b := (run p c good s v cmd n).proposal (v+n) (cmd (v+n))
    ThreeChain c f.log f.base ∧ f.base.grand = b ∧ b.Extends s.base := by
  let r := run p c good s v cmd
  have step (k : Nat) (live : p.Productive c good (v+k)) :
      (r (k+1)).base = node (r k).base (v+k) (cmd (v+k)) := by
    simp [r, run, tick, live, proposal]
  have shape : (r (n+3)).base = node
      (node (node (r n).base (v+n) (cmd (v+n))) (v+n+1) (cmd (v+n+1)))
      (v+n+2) (cmd (v+n+2)) := by
    rw [step (n+2) three, step (n+1) two, step n one]
    rfl
  have cert := (run_valid ok q p cmd (n+3)).1.cert
  change Certified c (r (n+3)).log (r (n+3)).base at cert
  refine ⟨⟨cert, ?_, ?_, ?_⟩, ?_, .step (run_valid ok q p cmd n).2.2⟩ <;>
    simp [show (run p c good s v cmd (n+3)).base = _ from shape, grand, parent, view, proposal, r]

/-- In the specified execution, for every lower bound on the view there is
a fresh post-GST commit. The command stream is arbitrary. -/
theorem safeNode_liveness (h : Honest c L good) (q : c.Quorum good)
    (fair : p.Fair c good) (cmd : Nat → Nat) (lower : Nat) :
    let start := frontier L (responders c good) + 1
    ∃ n b, let f := run p c good (recover c L good) start cmd (n+3)
           p.gst ≤ Pacemaker.start b.view ∧ lower ≤ b.view ∧
           b.view = start + n ∧ b.Extends (high c L good) ∧ ¬QC c L b ∧
           Preserves L f.log ∧ Honest c f.log good ∧ Committed c f.log b := by
  let v := frontier L (responders c good) + 1
  have ok : Ready c good (recover c L good) v := recovery h (Nat.lt_succ_self _)
  obtain ⟨w, hw, one, two, three⟩ := Pacemaker.window fair (max v lower)
  let n := w - v
  have eq : w = v + n := by unfold n; omega
  rw [eq] at one two three
  obtain ⟨chain, same, ext⟩ := consecutive ok q cmd n one two three
  obtain ⟨final, keep, _⟩ := run_valid ok q p cmd (n+3)
  let b := (run p c good (recover c L good) v cmd n).proposal (v+n) (cmd (v+n))
  refine ⟨n, b, one.1.1, show lower ≤ v + n by omega, rfl, ext, ?_, keep, final.honest,
    _, chain, ?_⟩
  · intro old
    exact Nat.not_lt_of_ge (Nat.le_add_right v n) (old_qc_bound ok q (x := b) old)
  · rw [same]; exact .refl _

/-- With the strict fault bound, the new commit extends every previous decision. -/
theorem extends_previous {a b : Block} {M : Log} (ok : Ready c good s v)
    (q : c.Quorum good) (keep : Preserves s.log M) (hon : Honest c M good)
    (few : 3 * c.mass (fun i => !good i) < c.total)
    (ha : Committed c s.log a) (hb : Committed c M b) (fresh : v ≤ b.view) :
    b.Extends a := by
  obtain ⟨t, chain, ext⟩ := ha
  have prev : Committed c M a := ⟨t, {chain with certified := chain.certified.persist keep}, ext⟩
  by_cases ba : b.Extends a
  · exact ba
  have ab : a.Extends b := by
    apply Classical.byContradiction; intro no
    exact safety hon few prev hb ⟨no, ba⟩
  have cert : Certified c s.log t.grand := chain.certified.parent.parent
  have earlier := old_qc_bound ok q (cert.votes chain.real)
  have := cert.ancestor_view (ext.trans ab)
  omega

end HotStuff
