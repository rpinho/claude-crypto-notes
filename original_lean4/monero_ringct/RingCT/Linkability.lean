import RingCT.Group

/-! The linkability component of a ring signature and a spent-image ledger. -/
set_option autoImplicit false

namespace RingCT
open Lean.Grind

/-- Only the public fields needed to state linkability. -/
structure Signature (A : Type) where
  ring : List A
  message : Nat
  image : A

variable {p : Nat} [NeZero p] {A : Type} [IntModule A]

namespace Cyclic
variable (c : Cyclic p A) (hp : A → A)

def publicKey (x : Fin p) : A := c.scale x c.G

def imageAt (x : Fin p) (P : A) : A := c.scale x (hp P)

def keyImage (x : Fin p) : A := c.imageAt hp x (c.publicKey x)

/-- Signing relation projected onto ring membership and the key image.
    The signing witness x is external to the public record. -/
def SignedBy (s : Signature A) (x : Fin p) : Prop :=
  x ≠ 0 ∧ c.publicKey x ∈ s.ring ∧ s.image = c.keyImage hp x

theorem publicKey_injective : Function.Injective c.publicKey :=
  c.scalar_injective c.G_ne

/-- For a fixed nonzero multiplier the map on public points is injective. -/
theorem imageAt_point_injective (inj : Function.Injective hp) {x : Fin p} (hx : x ≠ 0) :
    Function.Injective (c.imageAt hp x) := by
  intro P Q h
  exact inj (c.scale_injective hx h)

/-- For a fixed point, its hash must be nonzero to cancel it. -/
theorem imageAt_scalar_injective {P : A} (hP : hp P ≠ 0) :
    Function.Injective (fun x => c.imageAt hp x P) :=
  c.scalar_injective hP

/-- Different messages and different decoy sets do not change the image. -/
theorem double_spend_detection {s₁ s₂ : Signature A} {x : Fin p}
    (h₁ : c.SignedBy hp s₁ x) (h₂ : c.SignedBy hp s₂ x) :
    s₁.image = s₂.image :=
  h₁.2.2.trans h₂.2.2.symm

theorem same_public_key {s₁ s₂ : Signature A} {x y : Fin p}
    (h₁ : c.SignedBy hp s₁ x) (h₂ : c.SignedBy hp s₂ y)
    (same : c.publicKey x = c.publicKey y) : s₁.image = s₂.image := by
  cases c.publicKey_injective same
  exact c.double_spend_detection hp h₁ h₂

end Cyclic

/-- Record a fresh image, rejecting duplicates. -/
def record [DecidableEq A] (spent : List A) (s : Signature A) : Option (List A) :=
  if s.image ∈ spent then none else some (s.image :: spent)

/-- After successful registration, even intervening insertions cannot enable reuse. -/
theorem reject_reuse [DecidableEq A] {c : Cyclic p A} {hp : A → A}
    {s₁ s₂ : Signature A} {x : Fin p} {spent after : List A}
    (h₁ : c.SignedBy hp s₁ x) (h₂ : c.SignedBy hp s₂ x)
    (ok : record spent s₁ = some after) (later : List A) :
    record (later ++ after) s₂ = none := by
  unfold record at ok
  split at ok
  · contradiction
  · cases ok
    simp [record, c.double_spend_detection hp h₁ h₂]

end RingCT
