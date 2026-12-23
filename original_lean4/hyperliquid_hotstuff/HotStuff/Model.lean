import Std

namespace HotStuff

abbrev Voter := Nat
abbrev Group := Voter → Bool

def weight (stake : Voter → Nat) (s : Group) : List Voter → Nat
  | [] => 0
  | i :: is => (if s i then stake i else 0) + weight stake s is

structure Committee where
  members : List Voter
  unique : members.Nodup
  stake : Voter → Nat
  positive : 0 < weight stake (fun _ => true) members

namespace Committee

def mass (c : Committee) (s : Group) := weight c.stake s c.members
def total (c : Committee) := c.mass (fun _ => true)
def Quorum (c : Committee) (s : Group) := 2 * c.total ≤ 3 * c.mass s

variable {c : Committee} {s t : Group}

theorem mono (h : ∀ i ∈ c.members, s i → t i) : c.mass s ≤ c.mass t := by
  unfold mass
  generalize c.members = l at *
  induction l with
  | nil => exact Nat.le_refl _
  | cons i l ih =>
    have hi := h i (by simp)
    have rest := ih fun j hj => h j (by simp [hj])
    simp only [weight]
    cases hs : s i
    · simp; omega
    · simp [hi hs, rest]

theorem intersection (hs : c.Quorum s) (ht : c.Quorum t) :
    c.total ≤ 3 * c.mass (fun i => s i && t i) := by
  have bound : c.mass s + c.mass t ≤ c.total + c.mass (fun i => s i && t i) := by
    unfold total mass
    induction c.members with
    | nil => simp [weight]
    | cons i l ih =>
      cases h : s i <;> cases k : t i <;> simp only [weight, h, k, Bool.false_and,
        Bool.true_and, Bool.false_eq_true, ite_false, ite_true] <;> omega
  unfold Quorum at hs ht
  omega

end Committee

/-- A node's parent identifies its justification. View gaps encode skipped views. -/
inductive Block where
  | genesis
  | node (prev : Block) (round payload : Nat)
  deriving DecidableEq, Repr

namespace Block

def view : Block → Nat
  | genesis => 0
  | node _ v _ => v

def parent : Block → Block
  | genesis => genesis
  | node p _ _ => p

def grand (b : Block) := b.parent.parent

/-- Reflexive ancestry, with the descendant on the left. -/
inductive Extends : Block → Block → Prop
  | refl (a) : Extends a a
  | step {a b v d} : Extends b a → Extends (node b v d) a

theorem Extends.trans {a b x : Block} (h : x.Extends b) (k : b.Extends a) :
    x.Extends a := by
  induction h with
  | refl => exact k
  | step _ ih => exact .step (ih k)

theorem root (x : Block) : x.Extends genesis := by
  induction x with
  | genesis => exact .refl _
  | node _ _ _ ih => exact .step ih

def Conflict (a b : Block) := ¬a.Extends b ∧ ¬b.Extends a

theorem comparable {x a b : Block} (ha : x.Extends a) (hb : x.Extends b) :
    a.Extends b ∨ b.Extends a := by
  induction ha with
  | refl => exact .inl hb
  | step h ih =>
    cases hb with
    | refl => exact .inr (.step h)
    | step k => exact ih k

end Block

open Block

/-- Authenticated votes, newest first at each signer. -/
abbrev Log := Voter → List Block
def signers (L : Log) (b : Block) : Group := fun i => decide (b ∈ L i)
def QC (c : Committee) (L : Log) (b : Block) := c.Quorum (signers L b)

/-- Genesis is trusted. Every other certificate has a strictly older certified parent. -/
inductive Certified (c : Committee) (L : Log) : Block → Prop
  | genesis : Certified c L .genesis
  | node {p v d} : Certified c L p → p.view < v → QC c L (.node p v d) →
      Certified c L (.node p v d)

variable {c : Committee} {L : Log} {a b x : Block}

theorem Certified.parent (h : Certified c L b) : Certified c L b.parent := by
  cases h with
  | genesis => exact .genesis
  | node hp _ _ => exact hp

theorem Certified.older (h : Certified c L b) (hb : b ≠ Block.genesis) :
    b.parent.view < b.view := by
  cases h with
  | genesis => contradiction
  | node _ hv _ => exact hv

theorem Certified.votes (h : Certified c L b) (hb : b ≠ Block.genesis) : QC c L b := by
  cases h with
  | genesis => contradiction
  | node _ _ hq => exact hq

theorem Certified.ancestor_view (hx : Certified c L x) (h : x.Extends a) :
    a.view ≤ x.view := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans (ih hx.parent) (Nat.le_of_lt (hx.older (by simp)))

/-- The tip has a QC, as do its two immediate predecessors in consecutive views. -/
structure ThreeChain (c : Committee) (L : Log) (tip : Block) : Prop where
  certified : Certified c L tip
  last : tip.view = tip.parent.view + 1
  middle : tip.parent.view = tip.grand.view + 1
  real : tip.grand ≠ genesis

/-- A decision includes all ancestors of the directly committed grandparent. -/
def Committed (c : Committee) (L : Log) (a : Block) :=
  ∃ tip, ThreeChain c L tip ∧ tip.grand.Extends a

end HotStuff
