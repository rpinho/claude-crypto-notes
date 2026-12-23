import Std

/-! Fixed-stake Casper FFG. A checkpoint is identified by its path from genesis.
A history records which validators signed each distinct source/target pair. -/
namespace Casper

abbrev Checkpoint := List Nat
def genesis : Checkpoint := []
def epoch (c : Checkpoint) := c.length
def Ancestor (a b : Checkpoint) : Prop := a <+: b
def Conflict (a b : Checkpoint) : Prop := ¬ Ancestor a b ∧ ¬ Ancestor b a

structure Vote where
  src : Checkpoint
  tgt : Checkpoint
  deriving DecidableEq

def Vote.Valid (p : Vote) : Prop :=
  Ancestor p.src p.tgt ∧ epoch p.src < epoch p.tgt

def DoubleVote (p q : Vote) : Prop := p ≠ q ∧ epoch p.tgt = epoch q.tgt

def SurroundVote (outer inner : Vote) : Prop :=
  epoch outer.src < epoch inner.src ∧ epoch inner.src < epoch inner.tgt ∧
  epoch inner.tgt < epoch outer.tgt

abbrev History (V : Type) := V → Vote → Prop
variable {V : Type}

/-- The existential quantifiers range over ordered pairs, covering either orientation. -/
def Slashable (h : History V) (v : V) : Prop :=
  ∃ p q, h v p ∧ h v q ∧ (DoubleVote p q ∨ SurroundVote p q)

open Classical in
noncomputable def mass (w : V → Nat) (P : V → Prop) : List V → Nat
  | [] => 0
  | v :: vs => (if P v then w v else 0) + mass w P vs

structure Committee (V : Type) where
  members : List V
  unique : members.Nodup
  weight : V → Nat
  positive : 0 < mass weight (fun _ => True) members

noncomputable def Committee.stake (C : Committee V) (P : V → Prop) :=
  mass C.weight P C.members

noncomputable def Committee.total (C : Committee V) := C.stake (fun _ => True)

def Quorum (C : Committee V) (P : V → Prop) : Prop :=
  2 * C.total ≤ 3 * C.stake P

def Link (C : Committee V) (h : History V) (a b : Checkpoint) : Prop :=
  Vote.Valid ⟨a, b⟩ ∧ Quorum C (fun v => h v ⟨a, b⟩)

inductive Justified (C : Committee V) (h : History V) : Checkpoint → Prop where
  | root : Justified C h genesis
  | step {a b} : Justified C h a → Link C h a b → Justified C h b

def Finalized (C : Committee V) (h : History V) (a : Checkpoint) : Prop :=
  a = genesis ∨
  (Justified C h a ∧ ∃ b, Link C h a b ∧ epoch b = epoch a + 1)

theorem Finalized.justified {C : Committee V} {h : History V} {a : Checkpoint}
    (ha : Finalized C h a) : Justified C h a := by
  rcases ha with rfl | ⟨ja, _⟩
  · exact .root
  · exact ja

/-! Weighted counting. The overlap estimate also works for supersets of the
intersection, so each slashable validator contributes at most once. -/

theorem stake_mono (C : Committee V) {P Q : V → Prop} (imp : ∀ v, P v → Q v) :
    C.stake P ≤ C.stake Q := by
  unfold Committee.stake
  induction C.members with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    simp only [mass]
    apply Nat.add_le_add _ ih
    by_cases hv : P v
    · simp [hv, imp v hv]
    · simp [hv]

theorem quorum_mono {C : Committee V} {P Q : V → Prop}
    (hp : Quorum C P) (imp : ∀ v, P v → Q v) : Quorum C Q :=
  Nat.le_trans hp (Nat.mul_le_mul_left 3 (stake_mono C imp))

theorem quorum_overlap {C : Committee V} {P Q S : V → Prop}
    (hp : Quorum C P) (hq : Quorum C Q) (meet : ∀ v, P v → Q v → S v) :
    C.total ≤ 3 * C.stake S := by
  have count : C.stake P + C.stake Q ≤ C.total + C.stake S := by
    unfold Committee.total Committee.stake
    induction C.members with
    | nil => exact Nat.le_refl _
    | cons v vs ih =>
      simp only [mass, ite_true]
      by_cases p : P v
      · by_cases q : Q v
        · simp only [ite_eq_left p, ite_eq_left q, ite_eq_left (meet v p q)]
          omega
        · simp only [ite_eq_left p, ite_eq_right q]
          omega
      · simp only [ite_eq_right p]
        split <;> omega
  unfold Quorum at hp hq
  omega

end Casper
