import Common.Threshold.Main
import Fips204.Proof.Claims
import Fips204.Witness.Run.Sign65

/-! Closed instances of the note's game comparisons and its correctness claim. -/
noncomputable section
namespace Audit
open Common Common.Threshold Finset

/-- A toy approval record. Its two fields record the votes of machines 0 and 1. -/
abbrev vocabulary : Types where
  Id := Fin 3
  Card := Fin 3
  Pub := Unit
  Key := Bool
  Msg := Bool
  Sig := Bool × Bool
  Mark := Bool

def committee : Committee vocabulary := ⟨2, univ, 7⟩
def holding : Holding vocabulary := ⟨true, committee⟩
def req : Request vocabulary := ⟨holding, {0, 1}, true, ()⟩

/-- The toy verifier compares two votes with a message. It makes no authenticity claim. -/
abbrev votes : Scheme vocabulary Empty (fun _ => Unit) where
  In := Unit
  Out := Bool
  State := Nat
  setup := pure ((), fun _ => 0, ())
  card _ i := i
  given _ h := h = holding
  coins := .pure ()
  step _ _ x _ n := match x with
    | .inl (.sign r) => pure ((r.msg, [.release r.msg]), n + 1)
    | _ => pure ((false, []), n)
  ideal _ _ x := x.elim
  verify _ k m s := pure (k = true ∧ s.1 = m ∧ s.2 = m)

def marking : Marking votes where
  mark _ _ _ s := pure s.1

/-- Read two step replies and request precisely one corruption, of the third party. -/
def run : Adversary votes (Forgery vocabulary) := fun _ =>
  .ask (.step 0 0 (.inl (.sign req))) fun a =>
  .ask (.step 1 0 (.inl (.sign req))) fun b =>
  .ask (.corrupt 2) fun _ =>
  .ret ⟨holding, true, ((a.getD (false, [])).1, (b.getD (false, [])).1)⟩

theorem dealt : votes.Dealt := by
  intro i n x c s
  rcases x with cmd | msg
  · cases cmd <;> simp [Leaves, Prog.pure_eq]
  · simp [Leaves, Prog.pure_eq]

theorem oneCall : run.Corrupts 1 := by intro x; simp [run, Prog.Calls]
theorem usesBudget : ¬ run.Corrupts 0 := by
  intro h
  have := h ((), fun _ => none)
  simp [run, Prog.Calls] at this

theorem distinct : ∀ p, Function.Injective (votes.card p) := fun _ _ _ h => h
theorem covers : ∀ p, @Finset.image _ _ (fun a b => Classical.propDecidable (a = b)) (votes.card p) univ = committee.parties := by
  intro p
  let _ : DecidableEq vocabulary.Card := fun a b => Classical.propDecidable (a = b)
  exact Finset.image_id
theorem fits : committee.T ≤ committee.parties.card := by simp [committee, vocabulary]
theorem margin : 1 < committee.T := by decide
theorem tokenFree : votes.NoTokens := fun _ _ => rfl

def adaptive : Model votes := .one committee 1 True
def cap : Committee vocabulary → Nat := fun _ => 1
theorem below : ∀ c B, adaptive.tolerates c B → B.card < c.T := by
  rintro _ _ ⟨rfl, h⟩
  exact lt_of_le_of_lt h margin

/-- Check an actual play, including the output, both state changes and the corruption. -/
theorem played : Leaves (fun r => r.1.sig = (true, true) ∧ r.2.state 0 = 1 ∧
    r.2.state 1 = 1 ∧ r.2.log.Corrupt 2 ∧ r.2.log.events.length = 3)
    (adaptive.play ∅ run) := by
  simp [adaptive, Model.one, Model.play, run, Prog.serve, Model.answer, Model.noResharing,
    Log.Corrupt, Log.Started, Log.add, Prog.bind_eq, Prog.bind, sample, Prog.pure_eq, Leaves, req]

theorem accepts : Leaves id (votes.verify () true true (true, true)) := by
  exact ⟨rfl, rfl, rfl⟩
theorem rejects : Leaves (¬ ·) (votes.verify () true true (true, false)) := by
  exact fun h => Bool.false_ne_true h.2.2
theorem anchored (w : Log votes) (P : Fin 3 → Prop) : w.Anchored holding P := .inl rfl

-- Inferred proof types retain the complete conclusions of the imported comparisons.
section Instances
set_option linter.defProp false
def levels := hierarchy vocabulary Empty _ votes adaptive Env.closed ∅ run marking below
def release34 := levels.2.1 3 4 (by decide) (fun _ _ => tokenFree)
def approval14 := levels.1 1 4 (by decide)
def strongAtTwo := levels.2.2 2
def withDealer := guessing vocabulary Empty _ votes cap Env.closed run 1 2 dealt oneCall
def withAnchor := guessingSpared vocabulary Empty _ votes cap Env.closed run 1 2 oneCall
def fixedCommittee := adaptiveOne vocabulary Empty _ votes committee 1 Env.closed run
  distinct covers margin fits

#print axioms played
#print axioms accepts
#print axioms rejects
#print axioms anchored
#print axioms usesBudget
#print axioms levels
#print axioms release34
#print axioms approval14
#print axioms strongAtTwo
#print axioms withDealer
#print axioms withAnchor
#print axioms fixedCommittee
end Instances
end Audit

namespace StockRun
open Fips204 Fips204.Witness Fips204.Keccak

/-- Derive acceptance from correctness, discarding the vector theorem's own verdict. -/
theorem external65 :
    ∃ pk sk sig, keyGen ml65 real .least sign65.seed = some (pk, sk) ∧
      pk.length = 1952 ∧ sk.length = 4032 ∧ Paired ml65 real .least pk sk ∧
      sign ml65 real .least sk sign65.msg [] (.replicate 32 0) = some (some sig) ∧
      sha3 32 sig = sign65.sigSum ∧ verify ml65 real .least pk sign65.msg sig [] = some (some true) := by
  have stock : Stock ml65 := .inr (.inl rfl)
  obtain ⟨pk, sk, sig, hk, hs, digest, _⟩ := SignCase.holds stock sign65_check
  obtain ⟨gen, use⟩ := Fips204.correct ml65 stock real .least pk sk
  obtain ⟨pl, sl, pair⟩ := gen sign65.seed hk
  exact ⟨pk, sk, sig, hk, pl, sl, pair, hs, digest,
    (use sl pair sign65.msg (.replicate 32 0) [] [] sig).2.2.1 hs⟩

/-- Changing only the signing budget preserves key generation. -/
theorem sameKey (p : Params) (X : Xof) (b : Bound) (seed : Bytes) :
    keyGen p X {b with tries := 0} seed = keyGen p X b seed := rfl

theorem noAttempts (p : Params) (X : Xof) (b : Bound) (sk M rnd : Bytes) :
    signMu p X {b with tries := 0} sk M rnd = none := by
  simp only [signMu]
  cases expandA p X {b with tries := 0} (skDecode p sk).rho <;> rfl

def stopped : Bound := { Bound.least with tries := 0 }

/-- Keep the very same vector seed and a paired key, but no mode can return a signature. -/
theorem stopped65 :
    ∃ pk sk, keyGen ml65 real stopped sign65.seed = some (pk, sk) ∧
      sk.length = ml65.skLen ∧ Paired ml65 real stopped pk sk ∧
      ∀ M rnd ctx oid sig,
        signMu ml65 real stopped sk M rnd ≠ some sig ∧
        signInternal ml65 real stopped sk M rnd ≠ some sig ∧
        sign ml65 real stopped sk M ctx rnd ≠ some (some sig) ∧
        hashSign ml65 real stopped sk ctx oid M rnd ≠ some (some sig) := by
  obtain ⟨pk, sk, _, hk, _⟩ := external65
  have hk' := (sameKey ml65 real .least sign65.seed).trans hk
  have gen := (Fips204.correct ml65 (.inr (.inl rfl)) real stopped pk sk).1 sign65.seed hk'
  refine ⟨pk, sk, hk', gen.2.1, gen.2.2, ?_⟩
  intro M rnd ctx oid sig
  have fail : ∀ m, signMu ml65 real stopped sk m rnd = none :=
    fun m => noAttempts ml65 real .least sk m rnd
  by_cases h : ctx.length > 255 <;> simp [sign, hashSign, h, signInternal, fail]

#print axioms stopped65
#print axioms Fips204.correct
#print axioms Fips204.Witness.sign65_check
#print axioms external65
end StockRun
