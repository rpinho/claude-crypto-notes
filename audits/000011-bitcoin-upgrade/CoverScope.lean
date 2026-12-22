import Spec.Cover

namespace Audit
open Upgrade.Cover

-- One relied-on transaction (true), plus an unrelated ECC-only one (false).
-- Consistency requires that the latter occur at height one.
abbrev P : Protocol where
  Event := Unit
  Tx := Bool
  Wit := Bool
  Secret := Unit
  Key := Unit
  Msg := Unit
  items _ := ∅
  pqc w := w = true
  completes t w := t = true ∨ w = false
  conflict _ _ := False
  ancestor _ _ := False
  consistent o := false ∈ o.block 1
  needs _ := ∅
  own _ := False
  oneTime _ := False
  given _ _ := ∅
  gets _ _ := ∅
  called _ t := if t then some 0 else none
  usual _ _ := false
  backup _ _ := true
  payout _ := 1

abbrev d : Disabling := ⟨0, 0, False, 0, fun _ => False⟩
def baseline : Run P where
  events _ := ∅
  mined h _ w := h = 1 ∧ w = false
  sent h t w := h = 0 ∧ t = true ∧ w = false

theorem baselineLegal : baseline.Legal := by
  constructor
  · exact ⟨false, rfl, rfl⟩
  · intro h v hv; exact False.elim hv
  · intro h t w hw; exact ⟨.inr hw.2, fun _ h => False.elim h⟩
  · intro h t w x h' he; exact False.elim he
  · rintro h t w ⟨rfl,rfl,rfl⟩
    exact ⟨⟨.inr rfl, fun _ h => False.elim h⟩, 0, rfl, .inl ⟨rfl, rfl⟩⟩
  · intro t e c
    cases t <;> simp at c
    exact ⟨false, c.symm, rfl, rfl⟩

theorem before : baseline.Legal ∧ baseline.Unswitched ∧
    ∀ t e, P.called baseline.outline t = some e → Settled baseline.outline t (e+1) := by
  refine ⟨baselineLegal, ?_, ?_⟩
  · rintro h t w ⟨rfl,rfl,rfl⟩; exact ⟨rfl,rfl⟩
  · intro t e _; exact ⟨1, by omega, t, ⟨false,rfl,rfl⟩, .inl rfl⟩

theorem covered : Covered P := by
  constructor
  · intro r l t e c
    cases t <;> simp at c
    exact ⟨rfl, .inl rfl, fun _ h => False.elim h⟩
  · intro r l
    let s : Run P := {r with sent := baseline.sent}
    refine ⟨s, ?_, ?_, rfl⟩
    · constructor
      · exact l.consistent
      · intro h v hv x hx; exact False.elim hx
      · intro h t w m; exact ⟨(l.valid h t w m).1, fun _ h => False.elim h⟩
      · intro h t w x m hx; exact False.elim hx
      · rintro h t w ⟨rfl,rfl,rfl⟩
        exact ⟨⟨.inr rfl, fun _ h => False.elim h⟩, 0, rfl, .inl ⟨rfl, rfl⟩⟩
      · exact baselineLegal.answers
    · exact before.2.1

theorem noRun : ¬ ∃ r : Run P, Disabled d 1 d.c r := by
  rintro ⟨r, h⟩
  obtain ⟨w,m⟩ : ∃ w, r.mined 1 false w := h.legal.consistent
  have a : w = true := h.cutoff 1 false w m (by decide)
  have b : false = true ∨ w = false := (h.legal.valid _ _ _ m).1
  simp [a] at b

-- The exact cover_no_notice assumptions hold. Even Safe for payout 2 is vacuous.
theorem scope : Covered P ∧ Ordered P ∧ Guarantees P 1 1 1 ∧ 2 * 1 ≤ 1 + 1 ∧
    d.lag = 0 ∧ ¬ d.replace ∧ (¬ ∃ r : Run P, Disabled d 1 d.c r) ∧
    Safe P 2 d 1 d.c ∧ P.payout baseline.outline < 2 := by
  refine ⟨covered, ?_, fun _ _ _ _ _ => le_rfl, by decide, rfl, id, noRun,
          fun r h => (noRun ⟨r,h⟩).elim, by decide⟩
  exact ⟨⟨fun t => ⟨t, fun _ h => False.elim h⟩⟩, fun _ _ _ _ _ _ h => False.elim h⟩
#print axioms before
#print axioms scope
end Audit
