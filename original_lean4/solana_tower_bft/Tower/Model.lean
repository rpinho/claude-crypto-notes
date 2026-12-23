import Std

namespace Tower

abbrev Slot := Nat
abbrev Id := Nat

/-- One block per slot. Ancestry includes the block itself. -/
structure Tree where
  below : Slot → Slot → Bool
  refl : ∀ a, below a a = true
  trans : ∀ {a b c}, below a b = true → below b c = true → below a c = true
  time : ∀ {a b}, below a b = true → a ≤ b
  chain : ∀ {a b c}, below a c = true → below b c = true → a ≤ b → below a b = true

def Tree.conflict (f : Tree) (a b : Slot) : Bool := !f.below a b && !f.below b a

structure Vote where
  slot : Slot
  count : Nat
  deriving Repr, DecidableEq

def Vote.duration (v : Vote) := 2 ^ v.count
def Vote.deadline (v : Vote) := v.slot + v.duration

/-- Depth is one-based from the newest end *after* insertion. -/
def Vote.bump (v : Vote) (depth : Nat) : Vote :=
  if v.count < depth then { v with count := v.count + 1 } else v

abbrev Stack := List Vote

/-- Stop at the first live vote, even if something deeper has expired. -/
def pop (s : Slot) : Stack → Stack
  | [] => []
  | v :: vs => if v.deadline < s then pop s vs else v :: vs

def reinforce (depth : Nat) : Stack → Stack
  | [] => []
  | v :: vs => v.bump depth :: reinforce (depth + 1) vs

/-- The head is the current root. The tail records earlier permanent commitments. -/
structure State where
  votes : Stack := []
  roots : List Slot := []
  deriving Repr, DecidableEq

def empty : State := {}
def capacity := 31
def retained (t : State) (s : Slot) := (pop s t.votes).take (capacity - 1)

/-- Mechanical update, also used to replay signed votes during a lockout audit. -/
def advance (t : State) (s : Slot) : State :=
  let vs := pop s t.votes
  let rs := match vs[capacity - 1]? with
    | some v => v.slot :: t.roots
    | none => t.roots
  ⟨⟨s, 1⟩ :: reinforce 2 (retained t s), rs⟩

def lockOK (f : Tree) (t : State) (s : Slot) : Bool :=
  t.roots.all (fun r => f.below r s) &&
  (pop s t.votes).all (fun v => f.below v.slot s)

def newer (t : State) (s : Slot) : Bool :=
  t.votes.all (fun v => decide (v.slot < s)) && t.roots.all (fun r => decide (r < s))

/-- Each ID occurs once, regardless of how many votes it sends. -/
def weight (w : Id → Nat) (p : Id → Bool) : List Id → Nat
  | [] => 0
  | i :: ids => (if p i then w i else 0) + weight w p ids

structure Committee where
  ids : List Id
  unique : ids.Nodup
  power : Id → Nat
  positive : 0 < weight power (fun _ => true) ids

def Committee.stake (c : Committee) (p : Id → Bool) := weight c.power p c.ids
def Committee.total (c : Committee) := c.stake (fun _ => true)
def Confirmed (c : Committee) (p : Id → Bool) : Prop := 2 * c.total ≤ 3 * c.stake p
def SwitchProof (c : Committee) (p : Id → Bool) : Prop := 38 * c.total ≤ 100 * c.stake p

/-- One authenticated candidate per validator, supplied by the observer. -/
abbrev Evidence := Id → Option Slot

def alternative (f : Tree) (last next : Slot) (e : Evidence) (i : Id) : Bool :=
  match e i with
  | none => false
  | some b => decide (last < b ∧ b < next) && f.conflict last b

/-- The switch test uses the last vote before expiration processing. -/
def switchOK (f : Tree) (c : Committee) (t : State) (s : Slot) (e : Evidence) : Bool :=
  match t.votes with
  | [] => true
  | v :: _ => f.below v.slot s ||
      decide (38 * c.total ≤ 100 * c.stake (alternative f v.slot s e))

def step (f : Tree) (c : Committee) (t : State) (s : Slot) (e : Evidence) : Option State :=
  if newer t s && lockOK f t s && switchOK f c t s e then some (advance t s) else none

def run (f : Tree) (c : Committee) (t : State) : List (Slot × Evidence) → Option State
  | [] => some t
  | (s,e) :: xs => (step f c t s e).bind fun u => run f c u xs

theorem step_spec {f c t s e u} (h : step f c t s e = some u) :
    newer t s = true ∧ lockOK f t s = true ∧ switchOK f c t s e = true ∧ u = advance t s := by
  unfold step at h
  split at h
  · rename_i ok
    simp only [Bool.and_eq_true] at ok
    exact ⟨ok.1.1, ok.1.2, ok.2, (Option.some.inj h).symm⟩
  · contradiction

theorem switch_required {f c t s e u v vs}
    (h : step f c t s e = some u) (top : t.votes = v :: vs) (off : f.below v.slot s = false) :
    SwitchProof c (alternative f v.slot s e) := by
  have ok := (step_spec h).2.2.1
  simpa [switchOK, top, off, SwitchProof] using ok

end Tower
