import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Binary FRI over a field. Degrees are in WithBot ℕ, so the zero polynomial
also satisfies the strict bound when the degree budget is zero. -/

noncomputable section
open Polynomial Finset

namespace Fri
variable {F : Type*} [Field F]

section Polynomials

def evenPart (f : F[X]) := contract 2 f
def oddPart (f : F[X]) := contract 2 f.divX
def fold (a : F) (f : F[X]) := evenPart f + C a * oddPart f
def merge (g h : F[X]) := expand F 2 g + X * expand F 2 h

theorem coeff_evenPart (f : F[X]) (i : ℕ) : (evenPart f).coeff i = f.coeff (i * 2) :=
  coeff_contract (by decide) f i

theorem coeff_oddPart (f : F[X]) (i : ℕ) : (oddPart f).coeff i = f.coeff (i * 2 + 1) := by
  rw [oddPart, coeff_contract (by decide : 2 ≠ 0), coeff_divX]

theorem coeff_merge_even (g h : F[X]) (i : ℕ) : (merge g h).coeff (i * 2) = g.coeff i := by
  rw [merge, coeff_add, coeff_expand_mul (by decide : 0 < 2)]
  cases i with
  | zero => simp
  | succ j =>
    rw [show (j + 1) * 2 = j * 2 + 1 + 1 by omega, coeff_X_mul,
        coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), add_zero]

theorem coeff_merge_odd (g h : F[X]) (i : ℕ) : (merge g h).coeff (i * 2 + 1) = h.coeff i := by
  rw [merge, coeff_add, coeff_X_mul, coeff_expand_mul (by decide : 0 < 2),
      coeff_expand (by decide : 0 < 2), ite_eq_right (by omega), zero_add]

theorem decompose (f : F[X]) : merge (evenPart f) (oddPart f) = f := by
  ext n
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = i * 2 ∨ n = i * 2 + 1 := ⟨n / 2, by omega⟩
  · rw [coeff_merge_even, coeff_evenPart]
  · rw [coeff_merge_odd, coeff_oddPart]

theorem eval_merge (g h : F[X]) (x : F) :
    (merge g h).eval x = g.eval (x ^ 2) + x * h.eval (x ^ 2) := by
  simp [merge, expand_eq_comp_X_pow, eval_comp]

theorem eval_decompose (f : F[X]) (x : F) :
    f.eval x = (evenPart f).eval (x ^ 2) + x * (oddPart f).eval (x ^ 2) := by
  rw [← eval_merge, decompose]

theorem eval_fold (a y : F) (f : F[X]) :
    (fold a f).eval y = (evenPart f).eval y + a * (oddPart f).eval y := by
  simp [fold]

theorem fold_merge (a : F) (g h : F[X]) : fold a (merge g h) = g + C a * h := by
  have he : evenPart (merge g h) = g := by
    ext i
    rw [coeff_evenPart, coeff_merge_even]
  have ho : oddPart (merge g h) = h := by
    ext i
    rw [coeff_oddPart, coeff_merge_odd]
  rw [fold, he, ho]

theorem fold_linear (a c : F) (f g : F[X]) :
    fold a (C c * f + g) = C c * fold a f + fold a g := by
  ext i
  simp only [fold, coeff_add, coeff_C_mul, coeff_evenPart, coeff_oddPart]
  ring

theorem degree_fold_lt {f : F[X]} {d : ℕ} (hf : f.degree < ↑(2 * d)) (a : F) :
    (fold a f).degree < ↑d := by
  rw [degree_lt_iff_coeff_zero] at hf ⊢
  intro i hi
  rw [fold, coeff_add, coeff_C_mul, coeff_evenPart, coeff_oddPart,
      hf _ (by omega), hf (i * 2 + 1) (by omega), mul_zero, add_zero]

theorem degree_merge_lt {g h : F[X]} {d : ℕ} (hg : g.degree < ↑d) (hh : h.degree < ↑d) :
    (merge g h).degree < ↑(2 * d) := by
  rw [degree_lt_iff_coeff_zero] at hg hh ⊢
  intro n hn
  obtain ⟨i, rfl | rfl⟩ : ∃ i, n = i * 2 ∨ n = i * 2 + 1 := ⟨n / 2, by omega⟩
  · rw [coeff_merge_even, hg _ (by omega)]
  · rw [coeff_merge_odd, hh _ (by omega)]

end Polynomials

/-- Interpolate the two supplied values at x and -x, then evaluate at a. -/
def pairFold (x u v a : F) := (x * (u + v) + a * (u - v)) / (2 * x)

theorem consistency (f : F[X]) (x a : F) (hx : 2 * x ≠ 0) :
    pairFold x (f.eval x) (f.eval (-x)) a = (fold a f).eval (x ^ 2) := by
  rw [pairFold, div_eq_iff hx, eval_decompose f x, eval_decompose f (-x), neg_sq, eval_fold]
  ring

theorem pairFold_swap (x u v a : F) :
    pairFold (-x) v u a = pairFold x u v a := by
  unfold pairFold
  rw [mul_neg, show -x * (v + u) + a * (v - u) = -(x * (u + v) + a * (u - v)) by ring,
      neg_div_neg_eq]

theorem pairFold_line {x : F} (hx : 2 * x ≠ 0) (e o a : F) :
    pairFold x (e + x * o) (e + -x * o) a = e + a * o := by
  rw [pairFold, div_eq_iff hx]
  ring

section Collision
variable {x u v r s a b : F}

theorem collision_iff (hx : 2 * x ≠ 0) :
    pairFold x u v a = pairFold x r s a ↔
      a * ((u - v) - (r - s)) = x * ((r + s) - (u + v)) := by
  rw [pairFold, pairFold, div_left_inj' hx]
  constructor <;> intro h <;> linear_combination h

/-- Two challenges determine both entries, even for non-polynomial words. -/
theorem two_challenges (hx : 2 * x ≠ 0) (hab : a ≠ b)
    (ha : pairFold x u v a = pairFold x r s a)
    (hb : pairFold x u v b = pairFold x r s b) : (u, v) = (r, s) := by
  rw [collision_iff hx] at ha hb
  have hd : (u - v) - (r - s) = 0 := by
    apply (mul_eq_zero.mp (show (a - b) * ((u - v) - (r - s)) = 0 by
      linear_combination ha - hb)).resolve_left (sub_ne_zero.mpr hab)
  apply Prod.ext
  · change u = r
    apply mul_left_cancel₀ hx
    linear_combination ha + (x - a) * hd
  · change v = s
    apply mul_left_cancel₀ hx
    linear_combination ha - (x + a) * hd

theorem unique_bad (hx : 2 * x ≠ 0) (hne : (u, v) ≠ (r, s))
    (ha : pairFold x u v a = pairFold x r s a)
    (hb : pairFold x u v b = pairFold x r s b) : a = b :=
  by_contra fun hab => hne (two_challenges hx hab ha hb)

variable [Fintype F] [DecidableEq F]

def bad (x u v r s : F) : Finset F :=
  univ.filter fun a => pairFold x u v a = pairFold x r s a

theorem card_bad_le_one (hx : 2 * x ≠ 0) (hne : (u, v) ≠ (r, s)) :
    (bad x u v r s).card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  exact unique_bad hx hne (mem_filter.mp ha).2 (mem_filter.mp hb).2

/-- A parallel, distinct line has no collision. Otherwise the root is unique. -/
theorem card_bad_exact (hx : 2 * x ≠ 0) (hne : (u, v) ≠ (r, s)) :
    (bad x u v r s).card = if u - v = r - s then 0 else 1 := by
  split
  · rename_i he
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have h := (collision_iff hx).mp (mem_filter.mp ha).2
    rw [he, sub_self, mul_zero] at h
    have hall (b : F) : pairFold x u v b = pairFold x r s b := by
      rw [collision_iff hx, he, sub_self, mul_zero]
      exact h
    exact zero_ne_one (unique_bad hx hne (hall 0) (hall 1))
  · rename_i he
    apply le_antisymm (card_bad_le_one hx hne)
    apply card_pos.mpr
    refine ⟨x * ((r + s) - (u + v)) / ((u - v) - (r - s)), mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    rw [collision_iff hx, div_mul_cancel₀ _ (sub_ne_zero.mpr he)]

end Collision

section Domain
variable [DecidableEq F]

/-- Negation-stable, regular evaluation sets include the usual multiplicative cosets. -/
structure Domain (F : Type*) [Field F] where
  points : Finset F
  neg_mem : ∀ x ∈ points, -x ∈ points
  regular : ∀ x ∈ points, 2 * x ≠ 0

namespace Domain

/-- The translate cH of a finite subgroup of units containing -1. -/
def coset (H : Subgroup Fˣ) [Fintype H] (c : Fˣ) (hm : (-1 : Fˣ) ∈ H)
    (h2 : (2 : F) ≠ 0) : Domain F where
  points := univ.image fun h : H => (↑c : F) * ↑(h.val)
  neg_mem := by
    intro x hx
    obtain ⟨h, _, rfl⟩ := mem_image.mp hx
    refine mem_image.mpr ⟨⟨-1 * h.val, H.mul_mem hm h.property⟩, mem_univ _, ?_⟩
    simp
  regular := by
    intro x hx
    obtain ⟨h, _, rfl⟩ := mem_image.mp hx
    exact mul_ne_zero h2 (mul_ne_zero c.ne_zero h.val.ne_zero)

variable (D : Domain F)

def squares := D.points.image fun x => x ^ 2

theorem sq_mem {x : F} (hx : x ∈ D.points) : x ^ 2 ∈ D.squares :=
  mem_image_of_mem (fun x => x ^ 2) hx

theorem fiber {x : F} (hx : x ∈ D.points) :
    D.points.filter (fun z => z ^ 2 = x ^ 2) = {x, -x} := by
  ext z
  simp only [mem_filter, sq_eq_sq_iff_eq_or_eq_neg, mem_insert, mem_singleton]
  exact ⟨And.right, fun h => ⟨by rcases h with rfl | rfl <;> simp [hx, D.neg_mem _ hx], h⟩⟩

theorem fiber_card {y : F} (hy : y ∈ D.squares) :
    (D.points.filter (fun x => x ^ 2 = y)).card = 2 := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  have hne : x ≠ -x := by
    intro h
    apply D.regular x hx
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    exact h
  rw [D.fiber hx, card_pair hne]

theorem card_points : D.points.card = 2 * D.squares.card := by
  calc
    D.points.card = ∑ y ∈ D.squares, (D.points.filter fun x => x ^ 2 = y).card :=
      card_eq_sum_card_image (fun x => x ^ 2) _
    _ = ∑ _y ∈ D.squares, 2 := sum_congr rfl fun _ hy => D.fiber_card hy
    _ = _ := by simp [mul_comm]

/-- Pulling a set of bad outputs back through squaring costs at most a factor of two. -/
theorem lift_card_le (T : Finset F) :
    (D.points.filter fun x => x ^ 2 ∈ T).card ≤ 2 * T.card := by
  let S := D.points.filter fun x => x ^ 2 ∈ T
  calc
    S.card = ∑ y ∈ S.image (fun x => x ^ 2), (S.filter fun x => x ^ 2 = y).card :=
      card_eq_sum_card_image (fun x => x ^ 2) _
    _ ≤ ∑ _y ∈ S.image (fun x => x ^ 2), 2 := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      apply le_of_le_of_eq _ (D.fiber_card (D.sq_mem (mem_filter.mp hx).1))
      exact card_le_card (filter_subset_filter _ (filter_subset _ _))
    _ = 2 * (S.image fun x => x ^ 2).card := by simp [mul_comm]
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2

end Domain

open scoped Classical

/-- The choice of square root only fixes the ordering of a pair. -/
def root (y : F) := if h : ∃ x : F, x ^ 2 = y then h.choose else 0

omit [DecidableEq F] in
theorem root_sq (x : F) : root (x ^ 2) = x ∨ root (x ^ 2) = -x := by
  have h : ∃ z : F, z ^ 2 = x ^ 2 := ⟨x, rfl⟩
  rw [← sq_eq_sq_iff_eq_or_eq_neg, root, dite_eq_left h]
  exact h.choose_spec

def wordFold (w : F → F) (a y : F) := pairFold (root y) (w (root y)) (w (-root y)) a

omit [DecidableEq F] in
theorem wordFold_sq (w : F → F) (x a : F) :
    wordFold w a (x ^ 2) = pairFold x (w x) (w (-x)) a := by
  unfold wordFold
  rcases root_sq x with h | h
  · rw [h]
  · rw [h, neg_neg, pairFold_swap]

theorem fold_codeword (D : Domain F) (f : F[X]) (a : F) {y : F} (hy : y ∈ D.squares) :
    wordFold (fun x => f.eval x) a y = (fold a f).eval y := by
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  rw [wordFold_sq, consistency f x a (D.regular x hx)]

end Domain

section Counting
variable [DecidableEq F] (D : Domain F) (w z : F → F)

/-- Unnormalized Hamming distance on S. -/
def distOn (S : Finset F) (w z : F → F) := (S.filter fun x => w x ≠ z x).card

def entries (w : F → F) (y : F) := (w (root y), w (-root y))

def violations := D.squares.filter fun y => entries w y ≠ entries z y

def slopeErrors := (violations D w z).filter fun y =>
  w (root y) - w (-root y) ≠ z (root y) - z (-root y)

def roundDist (a : F) := distOn D.squares (wordFold w a) (wordFold z a)

theorem input_dist_le : distOn D.points w z ≤ 2 * (violations D w z).card := by
  apply le_trans _ (D.lift_card_le (violations D w z))
  apply card_le_card
  intro x hx
  obtain ⟨hm, hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm, mem_filter.mpr ⟨D.sq_mem hm, ?_⟩⟩
  intro he
  unfold entries at he
  rcases root_sq x with h | h
  · rw [h] at he
    exact hn (congrArg Prod.fst he)
  · rw [h, neg_neg] at he
    exact hn (congrArg Prod.snd he)

theorem roundDist_eq (a : F) :
    roundDist D w z a =
      ((violations D w z).filter fun y => wordFold w a y ≠ wordFold z a y).card := by
  unfold roundDist distOn
  congr 1
  ext y
  simp only [violations, mem_filter]
  refine ⟨fun h => ⟨⟨h.1, ?_⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  intro he
  apply h.2
  simp only [entries, Prod.mk.injEq] at he
  rw [wordFold, wordFold, he.1, he.2]


/-- Number of disagreeing fibers whose disagreement disappears at a. -/
def hidden (a : F) :=
  ((violations D w z).filter fun y => wordFold w a y = wordFold z a y).card

theorem hidden_add_dist (a : F) :
    hidden D w z a + roundDist D w z a = (violations D w z).card := by
  rw [roundDist_eq]
  exact card_filter_add_card_filter_not _

variable [Fintype F]

/-- Double counting over the *same* challenge for the entire domain. -/
theorem sum_hidden :
    ∑ a : F, hidden D w z a = (slopeErrors D w z).card := by
  unfold hidden slopeErrors
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  obtain ⟨hm, hn⟩ := mem_filter.mp hy
  have hr : root y ∈ D.points := by
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hm
    rcases root_sq x with h | h
    · rwa [h]
    · rw [h]
      exact D.neg_mem x hx
  rw [← card_filter, ite_not]
  exact card_bad_exact (D.regular _ hr) hn

/-- Exact rejection count out of |F| times the number of squared points. -/
theorem query_count :
    (∑ a : F, roundDist D w z a) + (slopeErrors D w z).card =
      Fintype.card F * (violations D w z).card := by
  rw [← sum_hidden, add_comm, ← sum_add_distrib]
  exact sum_const_nat (fun a _ => hidden_add_dist D w z a)

theorem query_bound :
    (Fintype.card F - 1) * (violations D w z).card ≤ ∑ a : F, roundDist D w z a := by
  have hs : (slopeErrors D w z).card ≤ (violations D w z).card :=
    card_le_card (filter_subset _ _)
  have he := query_count D w z
  rw [Nat.sub_mul, one_mul]
  omega

theorem distance_bound :
    (Fintype.card F - 1) * distOn D.points w z ≤ 2 * ∑ a : F, roundDist D w z a := by
  apply le_trans (Nat.mul_le_mul_left _ (input_dist_le D w z))
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (query_bound D w z)

/-- Tail bound for distance loss under a uniformly sampled field challenge. -/
theorem loss_count (k : ℕ) :
    (univ.filter fun a : F => k ≤ hidden D w z a).card * k ≤ (slopeErrors D w z).card := by
  rw [← sum_hidden]
  let S := univ.filter fun a : F => k ≤ hidden D w z a
  calc
    S.card * k = ∑ _a ∈ S, k := by simp
    _ ≤ ∑ a ∈ S, hidden D w z a := sum_le_sum fun _ ha => (mem_filter.mp ha).2
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

end Counting

section Proximity

/-- A linear combination of two Reed–Solomon polynomials with the same degree budget. -/
def combine (a b : F) (g h : F[X]) := C a * g + C b * h

theorem degree_combine_lt {d : ℕ} {g h : F[X]} (hg : g.degree < ↑d) (hh : h.degree < ↑d)
    (a b : F) : (combine a b g h).degree < ↑d := by
  rw [degree_lt_iff_coeff_zero] at hg hh ⊢
  intro i hi
  simp [combine, coeff_C_mul, hg i hi, hh i hi]

/-- Interpolate in the challenge variable, then interleave the resulting coefficients. -/
def recover (a b : F) (g h : F[X]) :=
  merge (combine (b / (b - a)) (-a / (b - a)) g h)
        (combine (-1 / (b - a)) (1 / (b - a)) g h)

theorem degree_recover_lt {d : ℕ} {g h : F[X]} (hg : g.degree < ↑d) (hh : h.degree < ↑d)
    (a b : F) : (recover a b g h).degree < ↑(2 * d) :=
  degree_merge_lt (degree_combine_lt hg hh _ _) (degree_combine_lt hg hh _ _)

theorem recover_pair {a b x : F} (hab : a ≠ b) (hx : 2 * x ≠ 0) (g h : F[X]) :
    let p := recover a b g h
    pairFold x (p.eval x) (p.eval (-x)) a = g.eval (x ^ 2) ∧
    pairFold x (p.eval x) (p.eval (-x)) b = h.eval (x ^ 2) := by
  have hba := sub_ne_zero.mpr (Ne.symm hab)
  simp only [recover, eval_merge, neg_sq, pairFold_line hx, combine, eval_add, eval_mul, eval_C]
  constructor <;> field_simp <;> ring

variable [DecidableEq F] (D : Domain F) (w : F → F)

/-- A word is within t symbol errors of the degree-<d evaluation code on S. -/
def Near (S : Finset F) (w : F → F) (d t : ℕ) : Prop :=
  ∃ f : F[X], f.degree < ↑d ∧ distOn S w (fun x => f.eval x) ≤ t

/-- Each original mismatch lies above a mismatch of at least one of the two folds. -/
theorem recover_distance {a b : F} (hab : a ≠ b) (g h : F[X]) :
    distOn D.points w (fun x => (recover a b g h).eval x) ≤
    2 * (distOn D.squares (wordFold w a) (fun y => g.eval y) +
         distOn D.squares (wordFold w b) (fun y => h.eval y)) := by
  let A := D.squares.filter fun y => wordFold w a y ≠ g.eval y
  let B := D.squares.filter fun y => wordFold w b y ≠ h.eval y
  apply le_trans _ ((D.lift_card_le (A ∪ B)).trans (Nat.mul_le_mul_left 2 (card_union_le A B)))
  apply card_le_card
  intro x hx
  obtain ⟨hm, hn⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hm, ?_⟩
  by_contra hmiss
  have ha : wordFold w a (x ^ 2) = g.eval (x ^ 2) :=
    by_contra fun he => hmiss (mem_union_left _ (mem_filter.mpr ⟨D.sq_mem hm, he⟩))
  have hb : wordFold w b (x ^ 2) = h.eval (x ^ 2) :=
    by_contra fun he => hmiss (mem_union_right _ (mem_filter.mpr ⟨D.sq_mem hm, he⟩))
  rw [wordFold_sq] at ha hb
  obtain ⟨hga, hhb⟩ := recover_pair hab (D.regular x hm) g h
  exact hn (congrArg Prod.fst (two_challenges (D.regular x hm) hab
    (ha.trans hga.symm) (hb.trans hhb.symm)))

theorem two_near_folds {a b : F} {d t u : ℕ} (hab : a ≠ b)
    (ha : Near D.squares (wordFold w a) d t) (hb : Near D.squares (wordFold w b) d u) :
    Near D.points w (2 * d) (2 * (t + u)) := by
  obtain ⟨g, hg, hga⟩ := ha
  obtain ⟨h, hh, hhb⟩ := hb
  exact ⟨recover a b g h, degree_recover_lt hg hh a b,
    (recover_distance D w hab g h).trans (Nat.mul_le_mul_left 2 (Nat.add_le_add hga hhb))⟩

open scoped Classical in
def nearChallenges [Fintype F] (d t : ℕ) :=
  univ.filter fun a : F => Near D.squares (wordFold w a) d t

/-- The approximating polynomial is free to depend on the challenge. -/
theorem proximity_bound [Fintype F] {d t : ℕ} (hfar : ¬ Near D.points w (2 * d) (4 * t)) :
    (nearChallenges D w d t).card ≤ 1 := by
  classical
  apply card_le_one.mpr
  intro a ha b hb
  by_contra hab
  apply hfar
  rw [show 4 * t = 2 * (t + t) by omega]
  exact two_near_folds D w hab (mem_filter.mp ha).2 (mem_filter.mp hb).2

end Proximity

omit [Field F] in
theorem distOn_zero_iff [DecidableEq F] {S : Finset F} {w z : F → F} :
    distOn S w z = 0 ↔ ∀ x ∈ S, w x = z x := by
  simp [distOn, eq_empty_iff_forall_notMem]

namespace Example5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
abbrev K := ZMod 5
local instance : Fintype (⊤ : Subgroup Kˣ) := Fintype.ofFinite _

def D : Domain K := Domain.coset ⊤ 1 (Subgroup.mem_top _) (by decide)

theorem mem_points {x : K} (hx : x ≠ 0) : x ∈ D.points := by
  refine mem_image.mpr ⟨⟨Units.mk0 x hx, Subgroup.mem_top _⟩, mem_univ _, ?_⟩
  simp

theorem sizes : D.points.card = 4 ∧ D.squares.card = 2 := by
  have hc : D.points.card = 4 := by
    unfold D Domain.coset
    dsimp only
    rw [card_image_of_injective _ (by
      intro u v huv
      apply Subtype.ext
      apply Units.ext
      simpa using huv), card_univ, Fintype.card_congr Subgroup.topEquiv.toEquiv,
      Fintype.card_units, ZMod.card]
  have := D.card_points
  omega

def cubic : K[X] := X ^ 3
def w (x : K) := x ^ 3

theorem fold_cubic (a : K) : fold a cubic = C a * X := by
  have hm : cubic = merge 0 X := by
    simp [cubic, merge, expand_X, pow_succ']
  rw [hm, fold_merge, zero_add]

theorem degree_witness :
    cubic.degree = ↑(3 : ℕ) ∧ cubic.degree < ↑(2 * (2 : ℕ)) ∧
    (fold 1 cubic).degree = ↑(1 : ℕ) ∧ (fold 1 cubic).degree < ↑(2 : ℕ) := by
  have hc : cubic.degree < ↑(2 * (2 : ℕ)) := by
    rw [cubic, degree_X_pow]
    decide
  exact ⟨degree_X_pow 3, hc, by simp [fold_cubic], degree_fold_lt hc _⟩

theorem folded {y : K} (hy : y ∈ D.squares) (a : K) : wordFold w a y = a * y := by
  have he := fold_codeword D cubic a hy
  rw [fold_cubic] at he
  unfold w
  simpa [cubic] using he

/-- The cubic cannot agree everywhere with an affine polynomial:
its fold at 1 takes distinct values at 1² and 2². -/
theorem far : ¬ Near D.points w (2 * 1) (4 * 0) := by
  rintro ⟨p, hp, he⟩
  have hw := distOn_zero_iff.mp (Nat.eq_zero_of_le_zero he)
  have hdeg := (degree_lt_iff_coeff_zero _ _).mp (degree_fold_lt (d := 1) hp 1)
  have hc : fold 1 p = C ((fold 1 p).coeff 0) := by
    ext i
    cases i with
    | zero => simp
    | succ i => rw [hdeg _ (by omega), coeff_C]; simp
  have hval (x : K) (hx : x ≠ 0) : x ^ 2 = (fold 1 p).coeff 0 := by
    have hm := mem_points hx
    have h := folded (D.sq_mem hm) 1
    rw [one_mul, wordFold_sq, hw x hm, hw (-x) (D.neg_mem _ hm),
        consistency p x 1 (D.regular x hm), hc, eval_C] at h
    exact h.symm
  exact (by decide : (1 : K) ^ 2 ≠ 2 ^ 2) ((hval 1 (by decide)).trans (hval 2 (by decide)).symm)

theorem sharp_proximity : nearChallenges D w 1 0 = {0} := by
  classical
  have hz : (0 : K) ∈ nearChallenges D w 1 0 := by
    refine mem_filter.mpr ⟨mem_univ _, 0, by simp, le_of_eq (distOn_zero_iff.mpr ?_)⟩
    intro y hy
    simp [folded hy]
  ext a
  rw [mem_singleton]
  exact ⟨fun ha => card_le_one.mp (proximity_bound D w far) a ha 0 hz, fun h => h.symm ▸ hz⟩

theorem sharp_pair :
    2 * (1 : K) ≠ 0 ∧ (w 1, w (-1)) ≠ ((0 : K), (0 : K)) ∧
    bad 1 (w 1) (w (-1)) 0 0 = {0} := by
  refine ⟨by decide, by unfold w; decide, ?_⟩
  ext a
  simp only [bad, mem_filter, mem_univ, true_and, mem_singleton]
  rw [collision_iff (by decide : 2 * (1 : K) ≠ 0)]
  rw [show w 1 - w (-1) - (0 - 0) = 2 by unfold w; decide,
      show (1 : K) * (0 + 0 - (w 1 + w (-1))) = 0 by unfold w; decide,
      mul_eq_zero, or_iff_left (by decide : (2 : K) ≠ 0)]

/-- At a = 0 both discrepancies vanish together. All other challenges detect both. -/
theorem round_profile (a : K) :
    roundDist D w (fun _ => 0) a = if a = 0 then 0 else 2 := by
  have hz (y : K) : wordFold (fun _ => 0) a y = 0 := by simp [wordFold, pairFold]
  split
  · rename_i ha
    apply distOn_zero_iff.mpr
    intro y hy
    rw [folded hy, hz, ha, zero_mul]
  · rename_i ha
    unfold roundDist distOn
    apply Eq.trans _ sizes.2
    congr 1
    apply filter_true_of_mem
    intro y hy
    rw [folded hy, hz]
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mul_ne_zero ha (pow_ne_zero 2 (right_ne_zero_of_mul (D.regular x hx)))

theorem sharp_query : ∑ a : K, roundDist D w (fun _ => 0) a = 8 := by
  simp_rw [round_profile]
  rw [sum_ite]
  simp [← ne_eq, filter_ne', ZMod.card]

end Example5
end Fri
