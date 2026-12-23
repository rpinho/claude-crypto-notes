import RingCT.Balance
import RingCT.Linkability

/-! Kernel-checked examples in the additive group of residues modulo seven. -/
set_option autoImplicit false

namespace RingCT.Seven
open Lean.Grind

theorem prime_order : 1 < 7 ∧ ∀ d : Nat, d ∣ 7 → d = 1 ∨ d = 7 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have le := Nat.le_of_dvd (by decide : 0 < 7) hd
  have test : ∀ k : Fin 8, k.val ∣ 7 → k.val = 1 ∨ k.val = 7 := by decide
  exact test ⟨d, Nat.lt_succ_of_le le⟩ hd

def group : Cyclic 7 (Fin 7) where
  order_gt_one := by decide
  inv x := x ^ 5
  inv_mul := by decide
  G := 1
  G_ne := by decide
  scale x P := x * P
  one_scale := Fin.one_mul
  add_scale := Semiring.right_distrib
  scale_add := Semiring.left_distrib
  mul_scale := Fin.mul_assoc
  generates P := ⟨P, Fin.mul_one P⟩

def H : Fin 7 := 3

def payment : Tx 7 where
  inputs := [⟨3, 2⟩, ⟨2, 4⟩]
  outputs := [⟨1, 1⟩, ⟨3, 2⟩]
  fee := 1
  rDiff := [1, 2]

theorem honest_payment :
    group.Balanced H payment ∧ payment.inputTotal = payment.outputDue ∧
    payment.rDiff.sum = payment.actualDiff ∧ payment.NoWrap := by
  have bounds : payment.NoWrap := by unfold Tx.NoWrap; decide
  have masks_ok : payment.rDiff.sum = payment.actualDiff := by decide
  have eq : payment.inputTotal = payment.outputDue := by decide
  exact ⟨(group.exact_masks_iff H payment (by decide) bounds masks_ok).mpr eq,
    eq, masks_ok, bounds⟩

/-- Inputs total 3, outputs plus fee total 5. The claimed mask sum is 4,
    while the actual difference is 3. Both sides of the check equal 4. -/
def mismatch : Tx 7 :=
  { payment with inputs := [⟨2, 2⟩, ⟨1, 4⟩], rDiff := [2, 2] }

theorem binding_nonvacuous :
    group.Balanced H mismatch ∧ mismatch.NoWrap ∧
    mismatch.inputTotal ≠ mismatch.outputDue ∧ group.logWitness mismatch = 3 ∧
    group.scale (group.logWitness mismatch) group.G = H := by
  have bal : group.Balanced H mismatch := by unfold Cyclic.Balanced; decide
  have bounds : mismatch.NoWrap := by unfold Tx.NoWrap; decide
  have bad : mismatch.inputTotal ≠ mismatch.outputDue := by decide
  exact ⟨bal, bounds, bad, by decide, group.balance_binding H mismatch bal bounds bad⟩

/-- Checking each individual amount is insufficient to bound the input total. -/
def wrapped : Tx 7 :=
  { payment with inputs := [⟨6, 2⟩, ⟨6, 4⟩] }

theorem wraparound :
    group.Balanced H wrapped ∧ wrapped.rDiff.sum = wrapped.actualDiff ∧
    wrapped.inputTotal ≠ wrapped.outputDue ∧ wrapped.valueGap = 0 ∧
    group.scale (group.logWitness wrapped) group.G ≠ H := by
  unfold Cyclic.Balanced
  decide

def first : Signature (Fin 7) := ⟨[1, 2, 5], 100, 4⟩
def second : Signature (Fin 7) := ⟨[2, 3, 6], 101, 4⟩

theorem spend_nonvacuous :
    group.SignedBy id first 2 ∧ group.SignedBy id second 2 ∧
    first.ring ≠ second.ring ∧ first.message ≠ second.message ∧
    first.image = second.image ∧ record [] first = some [4] ∧
    record [4] second = none := by
  have h₁ : group.SignedBy id first 2 := by unfold Cyclic.SignedBy; decide
  have h₂ : group.SignedBy id second 2 := by unfold Cyclic.SignedBy; decide
  have ok : record [] first = some [4] := by decide
  exact ⟨h₁, h₂, by decide, by decide, group.double_spend_detection id h₁ h₂,
    ok, reject_reuse h₁ h₂ ok []⟩

/-- Even on nonzero keys, injectivity of the hash alone does not imply
    injectivity when both the multiplier and public key vary together. -/
theorem injective_hash_is_insufficient :
    Function.Injective (id : Fin 7 → Fin 7) ∧
    ∃ x y : Fin 7, x ≠ 0 ∧ y ≠ 0 ∧ x ≠ y ∧ group.publicKey x ≠ group.publicKey y ∧
      group.keyImage id x = group.keyImage id y := by
  exact ⟨fun _ _ h => h, 1, 6, by decide⟩

end RingCT.Seven
