import Solution

/-!
ML-DSA-65. Test the original claims, including their nested call and game
premises. The successful FIPS transcript uses the note's test oracle echo.
The machine runs below separately invoke the actual Keccak claims.
-/
namespace Audit65
open MlDsa MlDsa.Signer MlDsa.Lang Skel
open MlDsa.Processor hiding first
open MlDsa.OnProgram (entry)
open MlDsa.Witness (pk₀ sk₀ first echo)
open MlDsa.Signer.Spec (Pass)

set_option maxHeartbeats 400000
set_option maxRecDepth 1024
attribute [local irreducible] pk₀ sk₀ first Fips.keyGen Fips.sign Fips.verify
  Spec.exec signer entry keccakOracle Gives Pass.sig Fips.signMu

def seed : Bytes := List.range 32
def coins : Bytes := List.replicate 32 165
def msg : Bytes := [0, 0, 76, 101, 97, 110]

theorem generated : Gives echo (Fips.keyGen seed) (some (pk₀, sk₀)) :=
  Witness.keys (ξ := seed) (by simp [seed])
theorem signed : Gives echo (Fips.sign sk₀ msg coins) (some first.sig) :=
  Witness.signs (M := msg) (by decide) coins

theorem accepted : Gives echo (Fips.verify pk₀ msg first.sig) (some true) :=
  Proved.correct echo seed pk₀ sk₀ msg coins first.sig generated signed

theorem keyFit : Fit .keygen [[], [], [], seed] :=
  ⟨seed, rfl, List.length_range, fun _ m => Nat.lt_trans (List.mem_range.mp m) (by decide)⟩
theorem skValid : sk₀.length = 4032 ∧ IsBytes sk₀ := PPf.key_fits generated
theorem msgValid : IsBytes msg := by unfold IsBytes msg; decide
theorem signFit (quick ext : Bool) : Fit (.sign quick ext) [[], msg, sk₀, coins] :=
  ⟨msg, sk₀, coins, rfl, msgValid, skValid.1, skValid.2, List.length_replicate,
    fun _ h => by rw [List.eq_of_mem_replicate h]; decide⟩

theorem pkValid : pk₀.length = 1952 ∧ IsBytes pk₀ := by
  unfold pk₀ Spec.pkOf
  exact ⟨Sig.Codec.length_pkEncode .., Sig.Codec.pkEncode_lt _ _⟩

theorem sigValid : first.sig.length = 3309 ∧ IsBytes first.sig := by
  refine ⟨?_, Witness.sig_bytes.2⟩
  obtain ⟨ok, _, rows⟩ := Witness.accepted
  rw [Pass.sig, if_pos ok]
  apply Sig.Encode.length_sigEncode
  rw [Sig.Encode.weight_to, Sig.Encode.weightTo_congr (h' := fun _ _ => false) _
    (fun i j hi _ => rows i j hi)]
  decide +kernel

theorem readable : Params.readable pk₀ msg first.sig := ⟨pkValid.1, sigValid.1⟩

/-- Even a well-formed key fits external mode with a message of the wrong length.
The branch in Claim.sign returns none before attempting to sign. -/
theorem shortExternal : Fit (.sign false true) [[], msg, sk₀, coins] ∧
    (if msg.length = 64 then Fips.signMu sk₀ msg coins else (pure none : Orc (Option Bytes))) = pure none :=
  ⟨signFit false true, if_neg (by decide)⟩

/-- Require both a ready starting state and an actual terminating run with
the claimed output and final clearing event. Fix junk to id. -/
def Completed {ε : Type} (B : Binary ε) (code : ε → Proc) (e : ε) (ins : List Bytes)
    (f : Orc Signer.Events) : Prop :=
  ∃ P s, let c := B.call code e P ins id false
    c.Ready s ins ∧ ∃ u, c.Runs keccakOracle s u ∧ Gives keccakOracle f (noLeak u) ∧
      u.getLast? = some (.leak c.clean)

private theorem finish {i : Bool} {e ins f} (fit : Fit e ins)
    (bounds : ∀ b ∈ ins, List.length b ≤ 2 ^ 32)
    (computes : Ends.Computes (signer entry i) entry e ins f) :
    Completed (signer entry i) entry e ins f := by
  obtain ⟨P, h⟩ := Proved.premises.1 i
  obtain ⟨s, ready⟩ := (h e ins fit bounds).2
  exact ⟨_, s, ready id false, computes keccakOracle _ id s (ready id false)⟩

theorem keyRun (i : Bool) :
    Completed (signer entry i) entry .keygen [[], [], [], seed]
      (Claim.told .keygen [[], [], [], seed] ((Fips.keyGen seed).map (·.getD ([], [])))) :=
  finish keyFit (by simp [seed]) (Proved.keygen i seed keyFit)

theorem signRun (i : Bool) :
    Completed (signer entry i) entry (.sign false false) [[], msg, sk₀, coins]
      (Claim.told (.sign false false) [[], msg, sk₀, coins]
        ((Fips.sign sk₀ msg coins).map fun r => (r.getD [], []))) :=
  finish (signFit false false) (by simp [msg, coins, skValid.1])
    (Proved.sign i false false msg sk₀ coins (signFit false false))

/-- Both targets can actually run the short external input. After dropping
machine leakage, the only event is an empty reply. -/
theorem emptyRun (i : Bool) :
    Completed (signer entry i) entry (.sign false true) [[], msg, sk₀, coins]
      (pure [.reply [] []]) := by
  have run := Proved.sign i false true msg sk₀ coins shortExternal.1
  have e : Spec.exec (.sign false true) [[], msg, sk₀, coins] = pure [.reply [] []] := by
    rw [Spec.exec, Spec.sign, if_pos rfl, if_neg (by decide)]
  simp only [if_pos rfl, shortExternal.2, Claim.told, e] at run
  exact finish shortExternal.1 (by simp [msg, coins, skValid.1]) run

abbrev verifier := fun _ : Unit => PCode.verify
theorem verifyRun (i : Bool) :
    Completed (signer verifier i) verifier () [pk₀, msg, first.sig, []]
      ((Fips.verify pk₀ msg first.sig).map fun r =>
        [.reveal first.sig] ++ [.reply [if r = some true then 1 else 0] []]) := by
  obtain ⟨P, s, ready⟩ := Proved.premises.2 i pk₀ msg first.sig (by
    simp [List.forall_mem_cons, pkValid.2, msgValid, sigValid.2, pkValid.1, sigValid.1,
      show msg.length = 6 by rfl])
  have run := Proved.verify i pk₀ msg first.sig ⟨pkValid.2, msgValid, sigValid.2⟩ keccakOracle P id s (ready id false)
  simp only [if_pos readable] at run
  exact ⟨P, s, ready id false, run⟩

/- The game uses the canonical callee. Exercise a key request and a signing
request, with a nonempty return value. Budgets quantify over every reply. -/
noncomputable abbrev calls := Processor.Finite.calls (signer entry) entry
abbrev Host := Bool × Shell Entry
def client (x : Host) : Prog (Cmd × Host) Ans Forgery :=
  .ask (.make, x) fun _ => .ask (.sign 0 false false [0, 0, 76, 101, 97, 110] (fun _ => 165), x)
    fun _ => .ret (0, [0, 0, 65], List.replicate 3309 1)
noncomputable abbrev off := Signer.unfit (signer entry) entry

theorem played : Plays (signer entry) entry calls := Proved.playable.1

theorem game (i : Bool) : ∃ H : Shell Entry, H.Ok (signer entry i) entry ∧
    let A := client (i, H)
    A.Budget (fun c => off c.2 c.1) 0 ∧ A.Budget (·.1.isXof) 0 ∧
    A.Budget (·.1.isMake) 1 ∧ A.Budget (·.1.isSign) 1 ∧
    ∃ u, (H.call (signer entry i) entry .keygen [[], [], [], seed]).Runs keccakOracle
      (H.start .keygen [[], [], [], seed]) u ∧ Gives keccakOracle (calls (i, H) .keygen [[], [], [], seed]) u := by
  have carries := (Proved.carried i).1
  obtain ⟨H, ok⟩ := carries.2.2.2.1
  have ready := ok .keygen [[], [], [], seed] (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by decide, nofun⟩, ⟨by decide, nofun⟩, ⟨by decide, nofun⟩,
      ⟨by simp [seed], fun _ m => Nat.lt_trans (List.mem_range.mp m) (by decide)⟩, nofun⟩)
    (by simp only [List.map_cons, List.map_nil, seed, List.length_range]; unfold entry; rfl)
  obtain ⟨_, noFault⟩ := Proved.premises.1 i
  obtain ⟨u, runs, _⟩ := carries.1 .keygen _ _ _ _ keccakOracle ready
    ((noFault _ _ keyFit (by simp [seed])).1 _)
  refine ⟨H, ok, ?_, ?_, ?_, ?_, u, runs, played (i,H) _ _ keccakOracle u runs⟩
  · simp [-List.reduceReplicate, client, Prog.Budget, off, Signer.unfit, Processor.unfit, ok]
  all_goals simp [-List.reduceReplicate, client, Prog.Budget, Cmd.isXof, Cmd.isMake, Cmd.isSign]

theorem boundApplied (i strong : Bool) :
    ∃ H : Shell Entry, H.Ok (signer entry i) entry ∧
      let A := client (i, H)
      let c := Signer.all 0 1 1
      succ calls strong A ≤ FinSum.lsum (List.range 1) (fun g =>
        (reduceM entry (binShows entry) A g).adv strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 510) := by
  obtain ⟨H, ok, h, q, k, n, _⟩ := game i
  exact ⟨H, ok, (Proved.unforgeable calls played strong _ 0 1 1 h q k n).1⟩

#print axioms Proved.unforgeable
#print axioms Proved.correct
#print axioms Proved.keygen
#print axioms Proved.sign
#print axioms Proved.verify
#print axioms keyFit
#print axioms skValid
#print axioms msgValid
#print axioms signFit
#print axioms pkValid
#print axioms sigValid
#print axioms finish
#print axioms played
#print axioms emptyRun
#print axioms generated
#print axioms signed
#print axioms accepted
#print axioms readable
#print axioms shortExternal
#print axioms keyRun
#print axioms signRun
#print axioms verifyRun
#print axioms game
#print axioms boundApplied
end Audit65
