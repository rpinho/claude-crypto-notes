import Std

/-! An abstract additive group of points, separate from its modular scalars. -/
set_option autoImplicit false

namespace RingCT
open Lean.Grind

/-- The inverse law on nonzero residues is the prime modulus condition we use.
    Only propositional generation is required, with no coordinate map on points. -/
structure Cyclic (p : Nat) [NeZero p] (A : Type) [IntModule A] where
  order_gt_one : 1 < p
  inv : Fin p → Fin p
  inv_mul : ∀ a, a ≠ 0 → inv a * a = 1
  G : A
  G_ne : G ≠ 0
  scale : Fin p → A → A
  one_scale : ∀ P, scale 1 P = P
  add_scale : ∀ a b P, scale (a + b) P = scale a P + scale b P
  scale_add : ∀ a P Q, scale a (P + Q) = scale a P + scale a Q
  mul_scale : ∀ a b P, scale (a * b) P = scale a (scale b P)
  generates : ∀ P, ∃ a, scale a G = P

namespace Cyclic
variable {p : Nat} [NeZero p] {A : Type} [IntModule A] (c : Cyclic p A)

theorem zero_scale (P : A) : c.scale 0 P = 0 := by
  have h := c.add_scale 0 0 P
  rw [AddCommMonoid.add_zero] at h
  grind

theorem scale_zero (x : Fin p) : c.scale x 0 = 0 := by
  have h := c.scale_add x 0 0
  rw [AddCommMonoid.add_zero] at h
  grind

theorem sub_scale (a b : Fin p) (P : A) :
    c.scale (a - b) P = c.scale a P - c.scale b P := by
  symm
  rw [AddCommGroup.sub_eq_iff, ← c.add_scale, AddCommGroup.sub_add_cancel]

theorem undo_scale {a : Fin p} (ha : a ≠ 0) (P : A) :
    c.scale (c.inv a) (c.scale a P) = P := by
  rw [← c.mul_scale, c.inv_mul a ha, c.one_scale]

theorem scale_injective {x : Fin p} (hx : x ≠ 0) :
    Function.Injective (c.scale x) := by
  intro P Q h
  simpa only [c.undo_scale hx] using congrArg (c.scale (c.inv x)) h

theorem scalar_injective {P : A} (hP : P ≠ 0) :
    Function.Injective (fun a => c.scale a P) := by
  intro a b h
  by_cases he : a - b = 0
  · exact AddCommGroup.sub_eq_zero_iff.mp he
  · have hz : c.scale (a - b) P = c.scale (a - b) 0 := by
      rw [c.sub_scale, c.scale_zero, AddCommGroup.sub_eq_zero_iff]
      exact h
    exact (hP (c.scale_injective he hz)).elim

/-- Every point has a unique scalar representation. -/
theorem generator_bijective :
    Function.Injective (fun a => c.scale a c.G) ∧ (∀ P, ∃ a, c.scale a c.G = P) :=
  ⟨c.scalar_injective c.G_ne, c.generates⟩

end Cyclic
end RingCT
