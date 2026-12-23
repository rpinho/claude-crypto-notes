import HotStuff.Liveness

namespace HotStuff
open Block Frame

/-- An open execution indexed by elapsed views. Outside timely honest views,
the next log may include arbitrary Byzantine signatures and legal honest votes.
Inside such a view, delivery is required only for enabled votes. -/
structure Execution (c : Committee) (good : Group) (p : Pacemaker) (v : Nat)
    (cmd : Nat → Nat) (f : Nat → Frame) : Prop where
  legal : ∀ n, Honest c (f n).log good
  keep : ∀ n, Preserves (f n).log (f (n+1)).log
  fresh : ∀ n, ∀ i ∈ c.members, good i → (state ((f n).log i)).last < v+n
  justify : ∀ n, p.Productive c good (v+n) →
    Certified c (f n).log (f n).base ∧ (f n).base.view < v+n
  reports : ∀ n, p.Productive c good (v+n) → ∀ i ∈ c.members, good i →
    (state ((f n).log i)).highQC.view ≤ (f n).base.view
  deliver : ∀ n, p.Productive c good (v+n) → ∀ i ∈ c.members, good i →
    let x := (f n).proposal (v+n) (cmd (v+n))
    CanVote c (f n).log (state ((f n).log i)) x → x ∈ (f (n+1)).log i
  relay : ∀ n, p.Productive c good (v+n) → p.Productive c good (v+n+1) →
    let x := (f n).proposal (v+n) (cmd (v+n))
    QC c (f (n+1)).log x → (f (n+1)).base = x

namespace Execution
variable {c : Committee} {good : Group} {p : Pacemaker} {v : Nat}
    {cmd : Nat → Nat} {f : Nat → Frame}

theorem ready (ex : Execution c good p v cmd f) (n : Nat)
    (live : p.Productive c good (v+n)) : Ready c good (f n) (v+n) := by
  obtain ⟨cert, older⟩ := ex.justify n live
  refine ⟨ex.legal n, cert, older, ?_⟩
  intro i hi hg d
  refine ⟨cert, older, ex.fresh n i hi hg, ?_⟩
  rcases (ex.legal n i hi hg).report.2.2.2 with e | lt
  · left; rw [e]; exact root _
  · exact .inr (Nat.lt_of_lt_of_le lt (ex.reports n live i hi hg))

theorem certify (ex : Execution c good p v cmd f) (q : c.Quorum good)
    (n : Nat) (live : p.Productive c good (v+n)) :
    Certified c (f (n+1)).log ((f n).proposal (v+n) (cmd (v+n))) := by
  have ok := ex.ready n live
  refine .node (ok.cert.persist (ex.keep n)) ok.older
    (Nat.le_trans q (Nat.mul_le_mul_left 3 (Committee.mono ?_)))
  intro i hi hg
  exact decide_eq_true (ex.deliver n live i hi hg (ok.enabled i hi hg _))

/-- Every such execution commits at arbitrarily high views. The proof needs no
restriction on Byzantine behavior in intervening views beyond the interface above. -/
theorem liveness (ex : Execution c good p v cmd f) (q : c.Quorum good)
    (fair : p.Fair c good) (lower : Nat) :
    ∃ n, let b := (f n).proposal (v+n) (cmd (v+n))
         p.gst ≤ Pacemaker.start b.view ∧ lower ≤ b.view ∧
         ¬QC c (f n).log b ∧ Committed c (f (n+3)).log b := by
  obtain ⟨w, hw, one, two, three⟩ := Pacemaker.window fair (max v lower)
  let n := w - v
  have eq : w = v+n := by unfold n; omega
  rw [eq] at one two three
  have link₁ := ex.relay n one two ((ex.certify q n one).votes (by simp [proposal]))
  have link₂ := ex.relay (n+1) two three
    ((ex.certify q (n+1) two).votes (by simp [proposal]))
  let b := (f n).proposal (v+n) (cmd (v+n))
  let t := (f (n+2)).proposal (v+n+2) (cmd (v+n+2))
  have top : Certified c (f (n+3)).log t := ex.certify q (n+2) three
  have shape : t = node (node b (v+n+1) (cmd (v+n+1))) (v+n+2) (cmd (v+n+2)) := by
    unfold t proposal
    rw [link₂]
    unfold proposal
    rw [link₁]
    rfl
  refine ⟨n, one.1.1, show lower ≤ v+n by omega, ?_, t, ⟨top, ?_, ?_, ?_⟩, ?_⟩
  · intro old
    exact Nat.lt_irrefl (v+n) (old_qc_bound (ex.ready n one) q (x := b) old)
  · rw [shape]; rfl
  · rw [shape]; rfl
  · rw [shape]; simp [grand, parent, b, proposal]
  · rw [shape]; exact .refl _

/-- The concrete pacemaker run implements the interface starting from any
honest log, so the open execution hypotheses are jointly satisfiable. -/
theorem of_run {L : Log} (h : Honest c L good) (q : c.Quorum good)
    (fresh : frontier L (responders c good) < v) (p : Pacemaker) (cmd : Nat → Nat) :
    Execution c good p v cmd (run p c good (recover c L good) v cmd) := by
  let r := run p c good (recover c L good) v cmd
  have ok (n : Nat) : Ready c good (r n) (v+n) :=
    (run_valid (recovery h fresh) q p cmd n).1
  refine ⟨fun n => (ok n).honest, fun n => (advance (ok n) q p (cmd (v+n))).2.1,
    fun n i hi hg => ((ok n).enabled i hi hg 0).fresh,
    fun n _ => ⟨(ok n).cert, (ok n).older⟩, ?_, ?_, ?_⟩
  · intro n liveNow i hi hg
    clear liveNow
    change (state ((r n).log i)).highQC.view ≤ (r n).base.view
    induction n with
    | zero => exact select_bound (responders c good) i (List.mem_filter.mpr ⟨hi, hg⟩)
    | succ n ih =>
      by_cases live : p.Productive c good (v+n)
      · have hist := ((ok (n+1)).honest i hi hg).report.2.2.1
        have step := delivered (ok n) live (cmd (v+n))
        have votes : (r (n+1)).log i = (r n).proposal (v+n) (cmd (v+n)) :: (r n).log i :=
          step.localLog i hi hg
        have base : (r (n+1)).base = (r n).proposal (v+n) (cmd (v+n)) := by
          simp [r, run, tick, live]
        rw [votes] at hist
        rw [votes, base]
        exact hist
      · have eq : r (n+1) = r n := by simp [r, run, tick, live]
        rw [eq]
        exact ih
  · intro n live i hi hg x _
    have step := delivered (ok n) live (cmd (v+n))
    change x ∈ (tick p c good (r n) (v+n) (cmd (v+n))).log i
    rw [step.localLog i hi hg]
    exact List.mem_cons_self ..
  · intro n live _ x _
    simp [run, tick, live, x]

end Execution
end HotStuff
