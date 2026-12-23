import RingCT.Group

/-! Balance of opened transactions. Amounts and fees are natural numbers.
    Masks and all scalars acting on points are residues modulo p. -/
set_option autoImplicit false

namespace RingCT
open Lean.Grind

structure Opening (p : Nat) where
  value : Nat
  mask : Fin p

/-- The claimed mask differences are separate from the masks in the openings. -/
structure Tx (p : Nat) where
  inputs : List (Opening p)
  outputs : List (Opening p)
  fee : Nat
  rDiff : List (Fin p)

variable {p : Nat} [NeZero p] {A : Type} [IntModule A]

def values (xs : List (Opening p)) : Nat := (xs.map Opening.value).sum

def masks (xs : List (Opening p)) : Fin p := (xs.map Opening.mask).sum

namespace Tx
variable (t : Tx p)

def inputTotal : Nat := values t.inputs
def outputDue : Nat := values t.outputs + t.fee
def actualDiff : Fin p := masks t.inputs - masks t.outputs
def valueGap : Fin p := Fin.ofNat p t.inputTotal - Fin.ofNat p t.outputDue
def maskGap : Fin p := t.rDiff.sum - t.actualDiff

def NoWrap : Prop := t.inputTotal < p ∧ t.outputDue < p

theorem gap_zero_iff (bounds : t.NoWrap) :
    t.valueGap = 0 ↔ t.inputTotal = t.outputDue := by
  rw [valueGap, AddCommGroup.sub_eq_zero_iff]
  constructor
  · intro h
    simpa only [Fin.val_ofNat, Nat.mod_eq_of_lt bounds.1, Nat.mod_eq_of_lt bounds.2]
      using congrArg Fin.val h
  · exact congrArg (Fin.ofNat p)
end Tx

private theorem reduce_add (a b : Nat) :
    Fin.ofNat p (a + b) = Fin.ofNat p a + Fin.ofNat p b :=
  Fin.ext (Nat.add_mod a b p)

namespace Cyclic
variable (c : Cyclic p A) (H : A)

def commit (v r : Fin p) : A := c.scale v H + c.scale r c.G

def commitments (xs : List (Opening p)) : A :=
  (xs.map fun o => c.commit H (Fin.ofNat p o.value) o.mask).sum

theorem commit_add (v r w s : Fin p) :
    c.commit H v r + c.commit H w s = c.commit H (v + w) (r + s) := by
  simp only [commit, c.add_scale]
  grind

theorem commitments_open (xs : List (Opening p)) :
    c.commitments H xs = c.commit H (Fin.ofNat p (values xs)) (masks xs) := by
  induction xs with
  | nil =>
    simp only [commitments, values, masks, List.map_nil, List.sum_nil,
      Fin.ofNat_zero, commit, c.zero_scale, AddCommMonoid.add_zero]
  | cons o xs ih =>
    change c.commit H (Fin.ofNat p o.value) o.mask + c.commitments H xs =
      c.commit H (Fin.ofNat p (o.value + values xs)) (o.mask + masks xs)
    rw [ih, c.commit_add, reduce_add]

variable (t : Tx p)

/-- The fee has zero mask. The right hand side uses the claimed differences. -/
def Balanced : Prop :=
  c.commitments H t.inputs - c.commitments H t.outputs - c.scale (Fin.ofNat p t.fee) H =
    c.scale t.rDiff.sum c.G

/-- Isolate the two discrepancies, including the sign of the mask discrepancy. -/
theorem balance_iff :
    c.Balanced H t ↔ c.scale t.valueGap H = c.scale t.maskGap c.G := by
  simp only [Balanced, commitments_open, commit, Tx.valueGap, Tx.maskGap, Tx.actualDiff,
    Tx.inputTotal, Tx.outputDue, reduce_add, c.sub_scale, c.add_scale]
  grind

/-- Candidate determined entirely by the opening data and the claimed differences. -/
def logWitness : Fin p := c.inv t.valueGap * t.maskGap

theorem balance_binding_mod (bal : c.Balanced H t)
    (bad : Fin.ofNat p t.inputTotal ≠ Fin.ofNat p t.outputDue) :
    c.scale (c.logWitness t) c.G = H := by
  have nz : t.valueGap ≠ 0 := fun h => bad (AddCommGroup.sub_eq_zero_iff.mp h)
  rw [logWitness, c.mul_scale, ← (c.balance_iff H t).mp bal, c.undo_scale nz]

/-- With both totals in range, any integer mismatch gives the same explicit witness. -/
theorem balance_binding (bal : c.Balanced H t) (bounds : t.NoWrap)
    (bad : t.inputTotal ≠ t.outputDue) : c.scale (c.logWitness t) c.G = H := by
  apply c.balance_binding_mod H t bal
  exact fun h => bad ((t.gap_zero_iff bounds).mp (AddCommGroup.sub_eq_zero_iff.mpr h))

theorem conservation (bal : c.Balanced H t) (bounds : t.NoWrap)
    (fails : c.scale (c.logWitness t) c.G ≠ H) : t.inputTotal = t.outputDue := by
  by_cases h : t.inputTotal = t.outputDue
  · exact h
  · exact (fails (c.balance_binding H t bal bounds h)).elim

/-- If the mask differences are exact, balance is equivalent to conservation. -/
theorem exact_masks_iff (hH : H ≠ 0) (bounds : t.NoWrap)
    (exactMasks : t.rDiff.sum = t.actualDiff) :
    c.Balanced H t ↔ t.inputTotal = t.outputDue := by
  rw [c.balance_iff, Tx.maskGap, exactMasks, AddCommGroup.sub_self, c.zero_scale,
    ← t.gap_zero_iff bounds]
  constructor
  · intro h
    exact c.scalar_injective hH (show c.scale t.valueGap H = c.scale 0 H by
      rw [c.zero_scale, h])
  · intro h
    rw [h, c.zero_scale]

end Cyclic
end RingCT
