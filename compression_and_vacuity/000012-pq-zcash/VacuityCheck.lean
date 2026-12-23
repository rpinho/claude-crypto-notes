import DeterministicCore
import PowerBound

/-! The compiler and polynomial-test examples use the original declarations.
The event equalities below are checked in Lean, independently of displayed arithmetic. -/
open RankedRecords.RankedCompiler
open RankedRecords.RankedCompiler.DeterministicCore
open RankedRecords.RankedCompiler.DeterministicCore.CoreInstances
open RankedRecords.RankedCompiler.NonvacuityRuns
open scoped Classical
noncomputable section
namespace CompilerAudit

-- A change of weights leaves every component used by World untouched.
def zeroGame : Game τ Unit :=
  { game1 nu1 with μ0 := SubP.point () 0 le_rfl, μ := fun _ => SubP.point () 0 le_rfl }

theorem zeroCrypto : zeroGame.Crypto coll clos 0 0 0 0 0 := by
  constructor <;> intros <;> simp [zeroGame, SubP.point]

theorem massContrast :
    () ∈ zeroGame.Brk ∧ zeroGame.μ0.m Set.univ = 0 ∧ zeroGame.μ0.m zeroGame.Brk ≤ 0 ∧
    (game1 nu1).μ0.m (game1 nu1).Brk = 1 / 10 ∧
    (game1 nu1).μ0.m (game1 nu1).Brk ≤ 3 / 10 := by
  obtain ⟨⟨w⟩, hc⟩ := world1 nu1
  have wz : World zeroGame :=
    ⟨w.ε, w.lk, w.sc, w.co, w.wf, w.loc, w.e1, w.len, w.sat⟩
  refine ⟨brk1, by simp [zeroGame, SubP.point], ?_, if_pos brk1, ?_⟩
  · simpa using break_bound zeroGame wz zeroCrypto
  · have h := break_bound (game1 nu1) w hc
    rw [show Fintype.card τ.Pos = 3 from Fintype.card_fin 3] at h
    linarith

abbrev target : Yy := (true, 1)
def outcome := s.ext k0 s.L target h1 true (top s k0 (fun _ _ => ()) target h1)
def missed : Set Unit :=
  { _ω | Check s (fun D => D) target h1 true h1 ∧ s.Bad k0.td target ∧
    ¬ ∃ y w, outcome = .base y w ∧ s.Base y w ∧ s.Bad k0.td y ∧ s.le k0.td y target }

-- Use the note's computed output, then discharge the universal output-alignment
-- premise by constructor injectivity. The event includes a valid, bad object.
theorem positiveExtraction :
    ∃ nu, () ∈ missed ∧ (game1 nu).μ0.m missed = 1 / 10 ∧
      (game1 nu).μ0.m missed ≤ 3 / 10 := by
  obtain ⟨nu, ⟨⟨w⟩, hc⟩, check, bad, run⟩ := nonvac_extract_break
  change outcome = .brk target h1 true nu at run
  have member : () ∈ missed := by
    refine ⟨check, bad, ?_⟩
    rintro ⟨y, b, e, _⟩
    rw [run] at e
    contradiction
  refine ⟨nu, member, if_pos member, ?_⟩
  have bound := extraction_bound (game1 nu) w hc (fun _ D => D) (fun _ _ _ => ())
    (fun _ _ _ => rfl) (fun _ => target) (fun _ => h1) (fun _ => true) (fun _ => h1)
    (fun _ _ _ _ _ e => by
      change outcome = .brk _ _ _ _ at e
      exact Res.brk.inj (run.symm.trans e))
  refine le_trans bound ?_
  rw [show Fintype.card τ.Pos = 3 from Fintype.card_fin 3]
  norm_num
end CompilerAudit

namespace RowAudit
open Polynomial Finset PolyMultLevels TowerLevels
local instance primeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev F := ZMod 5
abbrev E := AlgebraicClosure F
def points : Finset F := univ
def basis (j : Fin 2) : F[X] := X ^ (j : ℕ)
def row (i : Fin 2) (x : F) : F := if i = 0 then x ^ 3 else x ^ 3 + x
def rows (i : Fin 2) (x : points) := row i x.val

theorem independent : IsBasis basis := by
  constructor
  · rw [Fintype.linearIndependent_iff]
    intro c hc j
    have h := congrArg (fun p : F[X] => p.coeff j.val) hc
    fin_cases j <;> simpa [Fin.sum_univ_two, basis, coeff_X, coeff_one] using h
  · intro j
    rw [basis, degree_X_pow]
    exact_mod_cast j.isLt

theorem size : points.card = 5 := by simp [points, F, ZMod.card]
theorem distinct : row 0 1 ≠ row 1 1 := by decide

-- The two multipliers 1 and -1 cancel the cubic term. The residual is -X.
theorem exception {p : Prop} (hp : p) {z : Fin 2 → F[X]} (h0 : z 0 = 1) (h1 : z 1 = -1) :
    ¬ Basic E 2 1 5 0 rows z p := by
  intro ok
  have hs : 5 ≤ (univ : Finset points).card := by simp [size]
  obtain ⟨D, P, hf, _⟩ := (ok (-X) (by rw [degree_neg, degree_X]; norm_num) univ hs (by
    intro x _
    simp [Fin.sum_univ_two, h0, h1, rows, row, PolyMultLevels.ev]
    <;> ring)).2 hp
  apply conclusion_can_fail (Dom := points) (k := 2) (r := 1) (i := (0 : Fin 2))
    (U := fun i _ x => rows i x) (fun _ => by simp [rows, row]) hs
  exact ⟨D, fun i => ⟨fun _ => P i, hf.ne, hf.degD, fun _ => hf.degP i, fun _ => hf.eq i⟩⟩

def badPower (χ : Fin 2 → F × F) : Prop :=
  ¬ Basic E 2 1 5 0 rows (fun i => ∑ j, C ((χ j).1 * (χ j).2 ^ (i : ℕ)) * basis j)
    (IsLagrange basis ∨ 2 + 3 * 1 ≤ 5)
def badUniform (c : Fin 2 → Fin (1 + 1) → F) : Prop :=
  ¬ Basic E 2 1 5 0 rows (fun i => ∑ j, C (c i j) * basis j) True

theorem powers : 0 < Pr badPower ∧ Pr badPower ≤ 4 / 25 := by
  refine ⟨Pr_pos ![(1, -1), (0, 1)] ?_, ?_⟩
  · unfold badPower
    apply exception (p := IsLagrange basis ∨ 2 + 3 * 1 ≤ 5) (Or.inr (by decide)) <;> simp [Fin.sum_univ_two, basis]
  · have h := basic_powers_form (Ω := E) (k := 2) (r := 1) (As := 5) (w := 2)
      (by decide) (by decide) independent (by decide) 0 rows
    refine h.trans ?_
    norm_num [size, F, ZMod.card, Nat.choose]

-- The abstract row type in basic_uniform_form uses classical equality.
-- Transfer its bound to the concrete enumeration without reducing a 625-element set.
private theorem reindex {A : Type} {i : Fintype A} {p : A → Prop} {r : ℝ}
    (h : @Pr A i p ≤ r) (j : Fintype A) : @Pr A j p ≤ r := by
  rw [Subsingleton.elim j i]
  exact h

theorem uniform : 0 < Pr badUniform ∧ Pr badUniform ≤ 1 / 25 := by
  refine ⟨Pr_pos ![![1, 0], ![-1, 0]] ?_, ?_⟩
  · unfold badUniform
    apply exception trivial <;> simp [Fin.sum_univ_two, basis]
  · unfold badUniform
    have h := basic_uniform_form (Ω := E) (W := Fin 2) (k := 2) (r := 1) (As := 5)
      (by decide) independent (by decide) 0 rows
    have bound := reindex h (inferInstance : Fintype (Fin 2 → Fin (1 + 1) → F))
    refine bound.trans ?_
    norm_num [size, F, ZMod.card, Nat.choose]

-- No upper bound on the agreement threshold is required by the outer statements.
theorem unreachable (z : Fin 2 → F[X]) (p : Prop) :
    2 + 2 * 1 + 1 ≤ 6 ∧ 2 + 3 * 1 ≤ 6 ∧ Basic E 2 1 6 0 rows z p := by
  refine ⟨by decide, by decide, ?_⟩
  intro _ _ S hs
  have bound : S.card ≤ 5 := (card_le_univ S).trans (by simp [size])
  omega

def counted (χ : Fin 2 → F × F) : Prop :=
  ∃ g : F[X], g.degree < (2 + 1 : ℕ) ∧ ∃ S ⊆ points, 5 ≤ #S ∧
    (∀ x ∈ S, g.eval x = 0 + ∑ i : Fin 2,
      (∑ j, (χ j).1 * (χ j).2 ^ (i : ℕ) * (basis j).eval x) * row i x) ∧
    ¬ ∃ D : F[X], D ≠ 0 ∧ D.natDegree ≤ 1 ∧ ∀ i, ∃ P : F[X], P.degree < (2 + 1 : ℕ) ∧
      ∀ x ∈ S, D.eval x * row i x = P.eval x

theorem countedPowers : 0 < #{χ | counted χ} ∧ #{χ | counted χ} ≤ 100 := by
  constructor
  · refine card_pos.mpr ⟨![(1, -1), (0, 1)], mem_filter.mpr ⟨mem_univ _,
      -X, by rw [degree_neg, degree_X]; norm_num, points, Subset.rfl, size.ge, ?_, ?_⟩⟩
    · intro x _
      simp [Fin.sum_univ_two, basis, row] <;> ring
    · rintro ⟨D, hn, hd, h⟩
      obtain ⟨P, hp, he⟩ := h 0
      apply conclusion_can_fail (Dom := points) (k := 2) (r := 1) (i := ())
        (U := fun _ _ x => rows 0 x) (fun _ => by simp [rows, row]) (S := univ) (by simp [size])
      exact ⟨D, fun _ => ⟨fun _ => P, hn, hd, fun _ => hp, fun _ x _ => by
        simpa [PolyMultLevels.ev, rows] using he x x.property⟩⟩
  · have h := plain_power_bound points (k := 2) (r := 1) (w := 2) (A := 5)
      (by decide) (by decide) (by decide) basis independent.1
      (fun j => by rw [basis, natDegree_X_pow]; omega) 0 row
    simpa [counted, size, ZMod.card, Nat.choose, F] using h
end RowAudit

#print axioms DeterministicCore.break_bound
#print axioms DeterministicCore.extraction_bound
#print axioms PolyMultLevels.basic_powers_form
#print axioms PolyMultLevels.basic_uniform_form
#print axioms TowerLevels.plain_power_bound
#print axioms CompilerAudit.zeroCrypto
#print axioms CompilerAudit.massContrast
#print axioms CompilerAudit.positiveExtraction
#print axioms RowAudit.independent
#print axioms RowAudit.size
#print axioms RowAudit.distinct
#print axioms RowAudit.exception
#print axioms RowAudit.powers
#print axioms RowAudit.uniform
#print axioms RowAudit.unreachable
#print axioms RowAudit.countedPowers
#eval (List.range 5).map fun x => ((RowAudit.row 0 x).val, (RowAudit.row 1 x).val)
#eval (5 ^ 4, (2 * 5) ^ 2, 5 ^ 2)

-- Independent executable cross-check. On five points a polynomial of degree
-- at most four equals a quadratic iff its cubic and quartic coefficients vanish.
-- For these two rows those coefficients are the sums of the multiplier coefficients.
namespace Enumeration
open RowAudit
def scalars : List F := (List.range 5).map (fun i => (i : F))
def pairs : List (F × F) := scalars.product scalars
def trials := pairs.product pairs
def cancels (u v : F × F) : Bool := (u.1 + v.1 == 0) && (u.2 + v.2 == 0)
#eval ("power seeds", (trials.filter fun ((a,b),(c,d)) => cancels (a,c) (a*b,c*d)).length)
#eval ("uniform coefficients", (trials.filter fun (u,v) => cancels u v).length)
end Enumeration
