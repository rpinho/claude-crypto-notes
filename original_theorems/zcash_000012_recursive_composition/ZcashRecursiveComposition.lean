import Std

/-!
# Extraction along a ranked shielded IVC chain

All probabilities refer to one finite experiment. A program describes a producer
with its auxiliary information, including any replay strategy. Each application
of the extractor transforms that producer into one for the preceding height.
The one-step guarantee must cover these transformed programs in the same world.

The public block list is newest first. The result is an actual list of openings,
also newest first. A level can cover a batch of value and authorization facts.
The rank counts sequential transitions, not the height of an arbitrary merge tree.
-/

set_option autoImplicit false
namespace ZcashRecursiveComposition

/-- A nonempty list represents a uniform draw of an index. Repetition allows
arbitrary finite rational weights. A world can contain all random tapes. -/
structure Experiment (Ω : Type) where
  worlds : List Ω
  positive : 0 < worlds.length

namespace Experiment
variable {Ω : Type}
open scoped Classical

noncomputable def hits (xs : List Ω) (E : Ω → Prop) : Nat :=
  xs.countP (fun w => decide (E w))

noncomputable def prob (μ : Experiment Ω) (E : Ω → Prop) : Rat :=
  (hits μ.worlds E : Rat) / μ.worlds.length

private theorem count_cover (xs : List Ω) {E A B : Ω → Prop}
    (cover : ∀ w, E w → A w ∨ B w) :
    hits xs E ≤ hits xs A + hits xs B := by
  unfold hits
  induction xs with
  | nil => simp
  | cons w xs ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases he : E w
    · rcases cover w he with ha | hb
      · simp only [ha, he, ↓reduceIte]
        omega
      · simp only [hb, he, ↓reduceIte]
        omega
    · simp only [he, ↓reduceIte]
      omega

theorem union_bound (μ : Experiment Ω) {E A B : Ω → Prop}
    (cover : ∀ w, E w → A w ∨ B w) :
    μ.prob E ≤ μ.prob A + μ.prob B := by
  have hp := Rat.natCast_pos.mpr μ.positive
  have hi : (0 : Rat) ≤ (μ.worlds.length : Rat)⁻¹ := by
    rw [← Rat.one_mul ((μ.worlds.length : Rat)⁻¹), ← Rat.div_def,
      ← Rat.not_lt, Rat.div_lt_iff hp, Rat.zero_mul, Rat.not_lt]
    decide
  unfold prob
  simp only [Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add]
  exact Rat.mul_le_mul_of_nonneg_right
    (Rat.natCast_le_natCast.mpr (count_cover μ.worlds cover)) hi

theorem impossible (μ : Experiment Ω) {E : Ω → Prop} (h : ∀ w, ¬ E w) :
    μ.prob E = 0 := by
  simp [prob, hits, h, Rat.div_def]

theorem mono (μ : Experiment Ω) {E A : Ω → Prop} (h : ∀ w, E w → A w) :
    μ.prob E ≤ μ.prob A := by
  have u := μ.union_bound (E := E) (A := A) (B := fun _ => False)
    (fun w he => Or.inl (h w he))
  rw [μ.impossible (E := fun _ => False) (fun _ => id), Rat.add_zero] at u
  exact u
end Experiment

/-- Abstract counterparts of St, Blk, genesis, apply and the V/S sides of R.
State includes the frontier, anchor history and spent-set state in a ledger
instantiation. Block includes the public inputs, including any mint data. -/
structure Ledger where
  State : Type
  Block : Type
  VFact : Type
  SFact : Type
  VWit : Type
  SWit : Type
  genesis : State
  applyBlock : State → Block → Option State
  valueFacts : Block → List VFact
  spendFacts : Block → List SFact
  valueOK : VFact → VWit → Prop
  spendOK : SFact → SWit → Prop

structure Claim (L : Ledger) where
  blocks : List L.Block
  tip : L.State
  certificate : List UInt8

/-- Pair each public occurrence with its own witness, preserving order and
multiplicity even if two facts are equal. -/
structure Evidence (L : Ledger) where
  values : List (L.VFact × L.VWit)
  spends : List (L.SFact × L.SWit)

def Evidence.valid {L : Ledger} (e : Evidence L) (b : L.Block) : Prop :=
  e.values.map Prod.fst = L.valueFacts b ∧
  e.spends.map Prod.fst = L.spendFacts b ∧
  (∀ z ∈ e.values, L.valueOK z.1 z.2) ∧
  (∀ z ∈ e.spends, L.spendOK z.1 z.2)

structure Link (L : Ledger) where
  prev : Claim L
  block : L.Block
  evidence : Evidence L

/-- Public continuity and private evidence for the same block. -/
def Link.valid {L : Ledger} (a : Link L) (x : Claim L) : Prop :=
  x.blocks = a.block :: a.prev.blocks ∧
  L.applyBlock a.prev.tip a.block = some x.tip ∧
  a.evidence.valid a.block

/-- The program transformation and its output share one sample. The two
projections 'peel' and 'openBlock' may come from a single extraction call.
An omitted opening counts as failure on an accepted input. -/
structure PCD (L : Ledger) (Ω : Type) where
  Program : Type
  emit : Program → Ω → Claim L
  verify : Ω → Nat → Claim L → Bool
  peel : Nat → Program → Program
  openBlock : Nat → Program → Ω → Option (L.Block × Evidence L)
  cost : Program → Ω → Nat
  work : Nat → Program → Ω → Nat
  admissible : Nat → Program → Prop

namespace PCD
variable {L : Ledger} {Ω : Type} (M : PCD L Ω)

/-- Rank zero is checked directly. There is no probabilistic genesis call. -/
def accepts (w : Ω) (d : Nat) (x : Claim L) : Prop :=
  M.verify w d x = true ∧ x.blocks.length = d ∧ (d = 0 → x.tip = L.genesis)

def openLink (k : Nat) (p : M.Program) (w : Ω) : Option (Link L) :=
  (M.openBlock k p w).map fun bw => ⟨M.emit (M.peel k p) w, bw.1, bw.2⟩

/-- Independent specification of the required output. Every predecessor
certificate must verify and the last one must describe genesis. -/
inductive History (w : Ω) : Nat → Claim L → List (Link L) → Prop
  | base {x} : M.accepts w 0 x → History w 0 x []
  | step {k x a tail} : M.accepts w (k + 1) x → Link.valid a x →
      History w k a.prev tail → History w (k + 1) x (a :: tail)

theorem history_length {w d x xs} (h : M.History w d x xs) : xs.length = d := by
  induction h with
  | base => rfl
  | step _ _ _ ih => simp [ih]

/-- Fixed schedule, even after an absent opening. This simplifies worst-case
accounting. Missing rows cannot be accepted by History. -/
def extract : Nat → M.Program → Ω → List (Link L)
  | 0, _, _ => []
  | k + 1, p, w => (M.openLink k p w).toList ++ extract k (M.peel k p) w

def stepBad (k : Nat) (p : M.Program) (w : Ω) : Prop :=
  M.accepts w (k + 1) (M.emit p w) ∧
  ¬ (M.accepts w k (M.emit (M.peel k p) w) ∧
     ∃ a, M.openLink k p w = some a ∧ a.valid (M.emit p w))

def bad (d : Nat) (p : M.Program) (w : Ω) : Prop :=
  M.accepts w d (M.emit p w) ∧
  ¬ M.History w d (M.emit p w) (M.extract d p w)

/-- The root event implies a local failure or failure of the actual child.
This is a pointwise statement and does not resample the child's environment. -/
theorem split_failure (k : Nat) (p : M.Program) (w : Ω) :
    M.bad (k + 1) p w → M.stepBad k p w ∨ M.bad k (M.peel k p) w := by
  rintro ⟨ha, hf⟩
  by_cases hs : M.stepBad k p w
  · exact Or.inl hs
  have ok := Classical.byContradiction (fun hn => hs ⟨ha, hn⟩)
  obtain ⟨hc, a, he, hv⟩ := ok
  have parent : a.prev = M.emit (M.peel k p) w := by
    unfold openLink at he
    cases ht : M.openBlock k p w with
    | none => simp [ht] at he
    | some bw =>
      rw [ht] at he
      cases he
      rfl
  right
  refine ⟨hc, fun hh => hf ?_⟩
  rw [extract, he]
  exact History.step ha hv (parent.symm ▸ hh)

end PCD

/-- Sum of the first d powers of r, including the case r = 1. -/
def geom (r : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => r ^ k + geom r k

@[simp] theorem geom_one (d : Nat) : geom 1 d = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [geom, ih, Nat.add_comm]

/-- 'replays' counts additional runs of the current producer. 'overhead'
includes local bookkeeping and writing the output. -/
def timeBound (replays overhead d initial : Nat) : Nat :=
  (replays + 1) ^ d * initial + geom (replays + 1) d * overhead

theorem straight_line_time (overhead d initial : Nat) :
    timeBound 0 overhead d initial = initial + d * overhead := by
  simp [timeBound]

variable {L : Ledger} {Ω : Type}

/-- Local reduction contract. The step error is a joint probability of
acceptance and failure, quantified over the whole admissible producer class.
Closure also applies after failure because we run a fixed schedule.
The last two fields are pointwise bounds on metered work, including replays. -/
structure StepLaw (M : PCD L Ω) (μ : Experiment Ω) (eps_step : Rat)
    (replays overhead : Nat) : Prop where
  range : 0 ≤ eps_step ∧ eps_step ≤ 1
  closed : ∀ k p, M.admissible (k + 1) p → M.admissible k (M.peel k p)
  error : ∀ k p, M.admissible (k + 1) p → μ.prob (M.stepBad k p) ≤ eps_step
  work_le : ∀ k p, M.admissible (k + 1) p → ∀ w,
    M.work k p w ≤ replays * M.cost p w + overhead
  child_le : ∀ k p, M.admissible (k + 1) p → ∀ w,
    M.cost (M.peel k p) w ≤ M.cost p w + M.work k p w

/-- Additional work of the fixed schedule, excluding production of the root. -/
def PCD.extra (M : PCD L Ω) : Nat → M.Program → Ω → Nat
  | 0, _, _ => 0
  | k + 1, p, w => M.work k p w + extra M k (M.peel k p) w

variable {M : PCD L Ω} {μ : Experiment Ω} {eps_step : Rat} {replays overhead : Nat}

theorem extraction_time (law : StepLaw M μ eps_step replays overhead)
    (d : Nat) (p : M.Program) (hp : M.admissible d p) (w : Ω) (initial : Nat)
    (hc : M.cost p w ≤ initial) :
    initial + M.extra d p w ≤ timeBound replays overhead d initial := by
  induction d generalizing p initial with
  | zero => simp [PCD.extra, timeBound, geom]
  | succ k ih =>
    have bound : initial + M.work k p w ≤ (replays + 1) * initial + overhead := by
      have hw := law.work_le k p hp w
      have hm := Nat.mul_le_mul_left replays hc
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have child := law.child_le k p hp w
    have next := ih (M.peel k p) (law.closed k p hp) ((replays + 1) * initial + overhead)
      (by omega)
    rw [PCD.extra, ← Nat.add_assoc]
    apply Nat.le_trans (Nat.add_le_add_right bound _)
    apply Nat.le_trans next
    unfold timeBound
    rw [geom, Nat.pow_succ, Nat.mul_add, Nat.add_mul _ (geom _ _) overhead,
      Nat.mul_assoc, Nat.add_assoc]
    exact Nat.le_refl _

theorem extraction_error (law : StepLaw M μ eps_step replays overhead)
    (d : Nat) (p : M.Program) (hp : M.admissible d p) :
    μ.prob (M.bad d p) ≤ (d : Rat) * eps_step := by
  induction d generalizing p with
  | zero =>
    have hn : ∀ w, ¬ M.bad 0 p w := fun _ h => h.2 (.base h.1)
    rw [μ.impossible hn]
    simp
  | succ k ih =>
    have u := μ.union_bound (M.split_failure k p)
    have a := law.error k p hp
    have b := ih (M.peel k p) (law.closed k p hp)
    refine Rat.le_trans u (Rat.le_trans (Rat.add_le_add_right.mpr a) ?_)
    rw [Rat.natCast_add, Rat.add_mul,
        Rat.add_comm ((k : Rat) * eps_step)]
    rw [show ((1 : Nat) : Rat) = 1 from rfl, Rat.one_mul]
    exact Rat.add_le_add_left.mpr b

/-- Quantified depth-d composition. The event is acceptance with a deficient
extracted history. The time guarantee holds on every world, even on failure. -/
theorem recursive_extraction_soundness (law : StepLaw M μ eps_step replays overhead)
    (d : Nat) (p : M.Program) (hp : M.admissible d p) :
    μ.prob (M.bad d p) ≤ (d : Rat) * eps_step ∧
    ∀ w, M.cost p w + M.extra d p w ≤
      (replays + 1) ^ d * M.cost p w + geom (replays + 1) d * overhead :=
  ⟨extraction_error law d p hp,
   fun w => extraction_time law d p hp w (M.cost p w) (Nat.le_refl _)⟩

/-- Exact threshold for the linear error budget. At zero depth there is
no restriction on the step error beyond the range in the contract. -/
theorem depth_budget_iff (d : Nat) (eps_step eps_target : Rat) (ht : 0 ≤ eps_target) :
    (d : Rat) * eps_step ≤ eps_target ↔ d = 0 ∨ eps_step ≤ eps_target / d := by
  by_cases hz : d = 0
  · simp [hz, ht]
  · rw [or_iff_right hz, ← Rat.not_lt (a := eps_target / d),
        Rat.div_lt_iff' (Rat.natCast_pos.mpr (Nat.pos_of_ne_zero hz)), Rat.not_lt]

/-- For d > 0, set the per-step joint error at or below eps_target / d.
This condition is sufficient even for correlated calls. -/
theorem sufficient_depth_security (law : StepLaw M μ eps_step replays overhead)
    (d : Nat) (p : M.Program) (hp : M.admissible d p)
    (eps_target : Rat) (ht : 0 ≤ eps_target)
    (budget : d = 0 ∨ eps_step ≤ eps_target / d) :
    μ.prob (M.bad d p) ≤ eps_target :=
  Rat.le_trans (recursive_extraction_soundness law d p hp).1
    ((depth_budget_iff d eps_step eps_target ht).mpr budget)

/-- Transfer to a ledger property once it has been proved on complete
histories. The predicate can include a collision exception. -/
theorem ledger_transfer (law : StepLaw M μ eps_step replays overhead)
    (d : Nat) (p : M.Program) (hp : M.admissible d p)
    (safe : Ω → Claim L → Prop)
    (onHistory : ∀ w x xs, M.History w d x xs → safe w x) :
    μ.prob (fun w => M.accepts w d (M.emit p w) ∧ ¬ safe w (M.emit p w))
      ≤ (d : Rat) * eps_step := by
  apply Rat.le_trans _ (extraction_error law d p hp)
  exact μ.mono fun w h => ⟨h.1, fun hh => h.2 (onHistory w _ _ hh)⟩

end ZcashRecursiveComposition

/-!
## Sharpness and non-vacuity

A toy ledger increments a counter, with one value and one spend fact per block.
The producer at height k emits the correct chain. In world w the extractor
omits exactly the opening from height w + 1. On n equally weighted worlds each
step loses at most 1/n, and for every d ≤ n the total loss is exactly d/n.
-/
namespace ZcashRecursiveComposition.Sharpness

abbrev ledger : Ledger where
  State := Nat
  Block := Unit
  VFact := Nat
  SFact := Nat
  VWit := Nat
  SWit := Nat
  genesis := 0
  applyBlock s _ := some (s + 1)
  valueFacts _ := [7]
  spendFacts _ := [9]
  valueOK := Eq
  spendOK := Eq

def row : Evidence ledger := ⟨[(7, 7)], [(9, 9)]⟩

abbrev model : PCD ledger Nat where
  Program := Nat
  emit d _ := ⟨List.replicate d (), d, []⟩
  verify _ _ _ := true
  peel k _ := k
  openBlock k _ w := if w = k then none else some ((), row)
  cost d _ := d + 1
  work _ _ _ := 1
  admissible d p := p = d

def uniform (n : Nat) (hn : 0 < n) : Experiment Nat :=
  ⟨List.range n, by simpa using hn⟩

private theorem accepted (d w : Nat) : model.accepts w d (model.emit d w) := by
  simp [PCD.accepts, ledger]

private theorem local_cover (k w : Nat) : model.stepBad k (k + 1) w → w = k := by
  intro h
  by_cases he : w = k
  · exact he
  apply False.elim
  apply h.2
  refine ⟨accepted k w, ⟨model.emit k w, (), row⟩, ?_, ?_⟩
  · simp [PCD.openLink, he]
  · simp [Link.valid, Evidence.valid, row, model, ledger, List.replicate_succ]

private theorem at_most_one (n k : Nat) :
    Experiment.hits (List.range n) (fun w => w = k) ≤ 1 := by
  unfold Experiment.hits
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    simp only [decide_eq_true_eq]
    by_cases h : n = k
    · rw [ite_eq_left h, List.countP_eq_zero.mpr]
      · exact Nat.le_refl _
      · intro w hw
        simp only [decide_eq_true_eq]
        have := List.mem_range.mp hw
        omega
    · simpa [h] using ih

theorem local_law (n : Nat) (hn : 0 < n) :
    StepLaw model (uniform n hn) (1 / n) 0 1 := by
  have pos := Rat.natCast_pos.mpr hn
  constructor
  · constructor
    · rw [← Rat.not_lt, Rat.div_lt_iff pos, Rat.zero_mul]
      decide
    · rw [← Rat.not_lt, Rat.lt_div_iff pos, Rat.one_mul, Rat.not_lt]
      exact Rat.natCast_le_natCast.mpr (show 1 ≤ n from hn)
  · intro k p _
    rfl
  · intro k p hp
    change p = (k + 1 : Nat) at hp
    subst p
    apply Rat.le_trans ((uniform n hn).mono (local_cover k))
    unfold Experiment.prob uniform
    simp only [List.length_range]
    have nz : (n : Rat) ≠ 0 := by
      intro eq
      rw [eq] at pos
      exact (Rat.not_lt.mpr Rat.le_refl) pos
    rw [← Rat.not_lt, Rat.lt_div_iff pos, Rat.div_mul_cancel nz, Rat.not_lt]
    exact Rat.natCast_le_natCast.mpr (at_most_one n k)
  · intro k p _ w
    simp
  · intro k p hp w
    change p = (k + 1 : Nat) at hp
    subst p
    change k + 1 ≤ (k + 1) + 1 + 1
    omega

private theorem output_size (d w : Nat) :
    (model.extract d d w).length + (if w < d then 1 else 0) = d := by
  induction d with
  | zero => simp [PCD.extract]
  | succ k ih =>
    rw [PCD.extract, List.length_append]
    change (model.openLink k (k + 1) w).toList.length +
      (model.extract k k w).length + _ = _
    by_cases h : w = k
    · subst w
      simp [PCD.openLink] at ih ⊢
      omega
    · simp [PCD.openLink, h]
      split <;> split at ih <;> omega

private theorem failure (d w : Nat) (hw : w < d) : model.bad d d w := by
  refine ⟨accepted d w, fun ok => ?_⟩
  have hs := output_size d w
  rw [ite_eq_left hw, model.history_length ok] at hs
  omega

private theorem first_hits (n d : Nat) (hd : d ≤ n) :
    Experiment.hits (List.range n) (fun w => w < d) = d := by
  unfold Experiment.hits
  induction hd with
  | refl =>
    rw [List.countP_eq_length.mpr, List.length_range]
    intro w hw
    simp only [decide_eq_true_eq]
    exact List.mem_range.mp hw
  | step hn ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    simp [Nat.not_lt.mpr hn]

/-- Disjoint local failures attain the linear bound on every depth up to n. -/
theorem tight_example (n d : Nat) (hn : 0 < n) (hd : d ≤ n) :
    (uniform n hn).prob (model.bad d d) = (d : Rat) * (1 / n) := by
  apply Rat.le_antisymm (extraction_error (local_law n hn) d d rfl)
  apply Rat.le_trans _ ((uniform n hn).mono (failure d))
  unfold Experiment.prob uniform
  rw [first_hits n d hd, List.length_range, Rat.div_def, Rat.div_def, Rat.one_mul]
  exact Rat.le_refl

end ZcashRecursiveComposition.Sharpness

namespace ZcashRecursiveComposition

#check recursive_extraction_soundness
#check sufficient_depth_security

#print axioms Experiment.union_bound
#print axioms Experiment.impossible
#print axioms Experiment.mono
#print axioms PCD.history_length
#print axioms PCD.split_failure
#print axioms geom_one
#print axioms straight_line_time
#print axioms extraction_time
#print axioms extraction_error
#print axioms recursive_extraction_soundness
#print axioms depth_budget_iff
#print axioms sufficient_depth_security
#print axioms ledger_transfer
#print axioms Sharpness.local_law
#print axioms Sharpness.tight_example

end ZcashRecursiveComposition
