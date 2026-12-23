import Solution
import Witness.Cover

/-! Test all four public Appendix A propositions, with and without feasible disabled runs. -/
open Upgrade Upgrade.Cover
open scoped Classical
namespace Audit.Live
open Penalty Penalty.Tx Penalty.Wit

noncomputable abbrev P := contract {δ := 6}
abbrev notice : Disabling := ⟨1, 1, False, 0, fun _ => True⟩
abbrev immediate : Disabling := ⟨1, 0, False, 0, fun _ => False⟩
abbrev replaceNow : Disabling := ⟨1, 1, True, 0, fun _ => True⟩

/-- The call at 0 leads to a mined backup at 1, with one block of notice. -/
theorem withNotice : Safe P 1 notice 2 0 ∧ ∃ r : Run P, Disabled notice 2 0 r ∧
    r.mined 0 cheat free ∧ r.mined 1 penalty pqc ∧ P.payout r.outline = 1 := by
  have S := Solution.cover_notice P 1 2 0 notice (covered id id id id id) ordered
    (guarantees le_rfl (by decide)) (by decide) (by decide) id (alone_ecc id) (fun _ _ _ => trivial)
  obtain ⟨r, d, c, m⟩ := run_exists (d := notice) (Δ := 2) 6 (by decide)
  exact ⟨S, r, d, c, m, le_antisymm (by change (if _ then 1 else 0) ≤ 1; split <;> decide) (S r d)⟩

/-- The penalty takes all three blocks allowed at Δ = 2. -/
theorem withoutNotice : Safe P 1 immediate 2 1 ∧ ∃ r : Run P, Disabled immediate 2 1 r ∧
    r.sent 0 penalty ecc ∧ r.sent 1 penalty pqc ∧ P.called r.outline penalty = some 0 ∧
    ¬ Settled r.outline penalty 2 ∧ r.mined 3 penalty pqc ∧ 1 ≤ P.payout r.outline := by
  have S := Solution.cover_no_notice P 1 2 3 immediate (covered id id id id id) ordered
    (guarantees (by decide) (by decide)) (by decide) rfl id
  obtain ⟨r, d, e, b, c, late, m⟩ :=
    run_takes_allowance (Δ := 2) (l := 0) (sh := fun _ => False) 6 (by decide)
  exact ⟨S, r, d, e, b, c, late, m, S r d⟩

/-- At 1 the backup replaces the ECC witness before eviction at 2. -/
abbrev retry : Run P := story {δ := 6} replaceNow 2 1 3 penalty pqc none

theorem retryDisabled : Disabled replaceNow 2 1 retry := by
  have e : retry.sent 0 penalty ecc := sent_ecc (by decide)
  have b : retry.sent 1 penalty pqc := sent_again (by decide) (by decide) (by decide) id id
  refine disabled (.inr rfl) (by decide) (by decide) (fun h => if h = 0 then some ecc else some pqc)
    (spends_sent (by decide) b) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_
  · intro h w k; split_ifs at k <;> cases k
    exacts [spends_sent (by omega) e, spends_sent (by omega) b]
  · intro h w se _
    right
    split_ifs with z
    · subst h
      have : w = ecc := by simpa [story] using se
      subst w; exact ⟨ecc, rfl, fun _ => id⟩
    · exact ⟨pqc, rfl, by simp⟩
  · intro h w k
    split_ifs at k <;> cases k
    · exact .inr (.inr ⟨by simp, .inr ⟨trivial, pqc, by simp, by simp⟩⟩)
    · exact .inl (by simp)
  · intro h w k ev; split_ifs at k <;> cases k <;> simp at *; omega
  · intro s w k k'; split_ifs at k k' <;> cases k <;> cases k' <;> omega

theorem withReplacement : Safe P 1 replaceNow 2 1 ∧ Disabled replaceNow 2 1 retry ∧
    retry.sent 0 penalty ecc ∧ retry.sent 1 penalty pqc ∧ retry.mined 3 penalty pqc ∧
    1 ≤ P.payout retry.outline := by
  have S := Solution.cover_replacement P 1 2 1 0 1 replaceNow (covered id id id id id) ordered
    (guarantees (by decide) (by decide)) rfl (by decide) trivial (alone_pqc id) (fun _ _ _ => trivial)
  exact ⟨S, retryDisabled, sent_ecc (by decide), sent_again (by decide) (by decide) (by decide) id id,
    .inr (.inl ⟨rfl, rfl, rfl⟩), S retry retryDisabled⟩

theorem discreetRetry : Discreet P retry where
  preimages := by intro s t x _ i; simp [P, contract] at i
  once := by
    intro h k x y _ ot a b
    obtain rfl : k = Penalty.Key.once := ot
    have a' := seen retryDisabled.legal a
    have b' := seen retryDisabled.legal b
    simp [contract] at a' b'; grind
  whole := by
    intro s t k m t' w se i _ c j
    have t0 : t = penalty := se.1
    cases w <;> simp_all [P, contract]

/-- Switching actually occurred, and the corresponding unswitched run cannot be the same run. -/
theorem secondPart : Able P ∧ retry.Legal ∧ Discreet P retry ∧ ¬ retry.Unswitched ∧
    ∃ r : Run P, r.Legal ∧ r.Unswitched ∧ r.outline = retry.outline ∧ r ≠ retry := by
  have l := retryDisabled.legal
  have switched : ¬ retry.Unswitched := fun u => by cases (u 1 penalty pqc withReplacement.2.2.2.1).2
  obtain ⟨r, a, b, c⟩ := Solution.cover_second_part P retry able l discreetRetry
  exact ⟨able, l, discreetRetry, switched, r, a, b, c, fun eq => switched (eq ▸ b)⟩

#print axioms Solution.cover_notice
#print axioms Solution.cover_no_notice
#print axioms Solution.cover_replacement
#print axioms Solution.cover_second_part
#print axioms withNotice
#print axioms withoutNotice
#print axioms withReplacement
#print axioms secondPart
end Audit.Live

namespace Audit.Gap
open Audit.Live (notice immediate replaceNow)

/- A called payment needs the party's signature. A separate, obligatory transaction
   at height 4 accepts only the non-PQC witness none. -/
noncomputable abbrev P : Protocol where
  Event := Unit
  Tx := Bool
  Wit := Option Bool
  Secret := Unit
  Key := Unit
  Msg := Bool
  items
    | none => ∅
    | some b => {.signature () b}
  pqc w := w = some true
  completes t w := t = w.isSome
  conflict _ _ := False
  ancestor _ _ := False
  consistent o := false ∈ o.block 4
  needs _ := ∅
  own _ := True
  oneTime _ := False
  given _ _ := ∅
  gets _ _ := Set.univ
  called _ t := if t then some 0 else none
  usual _ _ := some false
  backup _ _ := some true
  payout o := if ∃ h, true ∈ o.block h then 1 else 0

def baseline (pay : Bool) : Run P where
  events _ := ∅
  sent h t w := h = 0 ∧ t = true ∧ w = some false
  mined h t w := h = 4 ∧ t = false ∧ w = none ∨ pay = true ∧ h = 1 ∧ t = true ∧ w = some false

theorem legal (b) : (baseline b).Legal := by
  constructor
  · exact ⟨none, .inl ⟨rfl, rfl, rfl⟩⟩
  · exact fun _ _ h => False.elim h
  · rintro h t w (⟨rfl, rfl, rfl⟩ | ⟨-, rfl, rfl, rfl⟩)
    · exact ⟨rfl, fun _ k => False.elim k⟩
    · refine ⟨rfl, fun i k => ?_⟩
      obtain rfl : i = .signature () false := k
      exact .inl (.inr ⟨0, by decide, true, some false, ⟨rfl, rfl, rfl⟩, rfl⟩)
  · exact fun _ _ _ _ _ _ => ⟨0, Nat.zero_le _, trivial⟩
  · rintro h t w ⟨rfl, rfl, rfl⟩
    exact ⟨⟨rfl, fun _ _ => ⟨0, le_rfl, trivial⟩⟩, 0, rfl, .inl ⟨rfl, rfl⟩⟩
  · intro t e c
    cases t <;> simp at c
    exact ⟨some false, c.symm, rfl, rfl⟩

theorem usual (b) : (baseline b).Unswitched := by
  rintro h t w ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl⟩

theorem control : (baseline true).Legal ∧ (baseline true).Unswitched ∧
    P.called (baseline true).outline true = some 0 ∧ Settled (baseline true).outline true 1 ∧
    P.payout (baseline true).outline = 1 ∧ (baseline false).Legal ∧ (baseline false).Unswitched ∧
    P.payout (baseline false).outline = 0 := by
  refine ⟨legal _, usual _, rfl, ⟨1, le_rfl, true, ⟨some false, .inr ⟨rfl,rfl,rfl,rfl⟩⟩, .inl rfl⟩,
    ite_eq_left ⟨1, some false, .inr ⟨rfl, rfl, rfl, rfl⟩⟩, legal _, usual _, ite_eq_right ?_⟩
  rintro ⟨h, w, m⟩; simp [baseline] at m

theorem ordered : Ordered P :=
  ⟨⟨fun t => ⟨t, fun _ h => False.elim h⟩⟩, fun _ _ _ _ _ _ h => False.elim h⟩

theorem can (r : Run P) (t e) (c : P.called r.outline t = some e) (b : Bool) :
    Makes r.outline e t (some b) := by
  cases t <;> simp at c
  exact ⟨rfl, fun _ _ => ⟨0, Nat.zero_le _, trivial⟩⟩

theorem covered : Covered P where
  unaided r _ t e c := ⟨rfl, can r t e c true⟩
  harmless r l := by
    refine Solution.cover_second_part P r (fun r _ t e c => can r t e c false) l ⟨?_, ?_, ?_⟩
    · intro s t x _ i; cases (show Item.preimage x = Item.signature () true from i)
    · exact fun _ _ _ _ _ ot => False.elim ot
    · intro s t k m t' w se _ _ cp mem
      obtain ⟨-, e, c, -⟩ := l.sends _ _ _ se
      cases t <;> simp at c
      cases w
      · exact False.elim mem
      · exact cp

/-- Neither class of witness can be first supplied by the adversary. -/
theorem exclusive (K : P.Wit → Prop) : Alone P K := by
  intro r legalRun t e h w c kw v
  cases t <;> simp at c
  cases w with
  | none => cases v.1
  | some b =>
    rcases v.2 (.signature () b) rfl with (⟨_, _, g⟩ | ⟨s, lt, u, w, se, i⟩) | other | ⟨ot, _⟩
    · exact False.elim g
    · have same : w = some b := by cases w <;> simp_all [P]
      subst w
      -- Only true can have been called, by legality of this earlier send.
      have call := legalRun.sends s u (some b) se
      obtain ⟨_, _, cu, _⟩ := call
      cases u <;> simp at cu
      exact ⟨s, lt, _, se, kw⟩
    · exact (other trivial).elim
    · exact False.elim ot

theorem guarantee (Δ D : ℕ) : Guarantees P 1 Δ D := by
  intro r _ _ h timely
  have mined (s) (st : Settled r.outline true s) : ∃ h, true ∈ r.outline.block h := by
    obtain ⟨h, _, t, m, rfl | c | ⟨_, a, _⟩⟩ := st
    exacts [⟨h, m⟩, False.elim c, False.elim a]
  exact (ite_eq_left ((timely true 0 rfl).elim (mined _) (fun p => mined _ p.2))).ge

theorem noRun {d : Disabling} (cut : d.c + d.valid < 4) (Δ b : ℕ) : ¬ ∃ r : Run P, Disabled d Δ b r := by
  rintro ⟨r, run⟩
  obtain ⟨w, m⟩ : ∃ w, r.mined 4 false w := run.legal.consistent
  obtain rfl : w = some true := run.cutoff 4 false w m cut
  cases (run.legal.valid _ _ _ m).1

theorem vacuous {d : Disabling} (cut : d.c + d.valid < 4) (Δ b : ℕ) :
    (¬ ∃ r : Run P, Disabled d Δ b r) ∧ ∀ x, Safe P x d Δ b :=
  ⟨noRun cut Δ b, fun _ r h => (noRun cut Δ b ⟨r, h⟩).elim⟩

theorem threeClaims : Safe P 1 notice 2 0 ∧ Safe P 1 immediate 2 1 ∧ Safe P 1 replaceNow 2 1 :=
  ⟨Solution.cover_notice P 1 2 0 notice covered ordered (guarantee 2 2) (by decide) (by decide)
     id (exclusive _) (fun _ _ _ => trivial),
   Solution.cover_no_notice P 1 2 3 immediate covered ordered (guarantee 2 3) (by decide) rfl id,
   Solution.cover_replacement P 1 2 1 0 1 replaceNow covered ordered (guarantee 2 3) rfl (by decide)
     trivial (exclusive _) (fun _ _ _ => trivial)⟩

theorem allTargets : ∀ x, Safe P x notice 2 0 ∧ Safe P x immediate 2 1 ∧ Safe P x replaceNow 2 1 :=
  fun x => ⟨(vacuous (d := notice) (by decide) 2 0).2 x,
    (vacuous (d := immediate) (by decide) 2 1).2 x, (vacuous (d := replaceNow) (by decide) 2 1).2 x⟩

/-- The ordinary protocol does not guarantee two units even for a timely run. -/
theorem separates : ¬ Guarantees P 2 2 2 ∧ Safe P 2 notice 2 0 := by
  refine ⟨fun g => ?_, (allTargets 2).1⟩
  have lo := g (baseline true) (legal _) (usual _) 0 (by
    intro t e c
    cases t <;> simp at c
    exact .inl (control.2.2.2.1.mono (by omega)))
  rw [control.2.2.2.2.1] at lo
  omega

#print axioms control
#print axioms exclusive
#print axioms threeClaims
#print axioms noRun
#print axioms allTargets
#print axioms separates
end Audit.Gap
