# FAEST claim-vs-proven audit

**Verdict.** The core Lean development builds, and all 519 advertised propositions have typechecked proofs. The strongest security conclusions are **conditional inequalities in specified games**. The proofs leave numerical assumptions about AES and a change of hash model between the main protocol and single-signer results. The authors clearly identify both limits. I found one numerical table entry that overstates the joint budget on a literal reading, and a missing group-size qualification. Neither is a contradiction in Lean.

**Scope.** I read `README.md:1–242` and `SOUNDNESS.md:1–277`. All source paths below and in the appendices are relative to

`<repo>/notes/000006-faest`

All generated files and builds are under

`<audit_root>/megaswarm/000006-faest/results/`

I scanned every Lean source, checked every advertised core proposition against its proof, and traced selected games and hypotheses manually. The source scan covers 1,190 files and 203,759 lines. The main project has 1,131 files. The 59 files under `lean/ties/` received source inspection only. The separate build could not resolve Aeneas. I did not recheck every paper argument, Rust binary, test vector, timing result or external reference. This audit concerns local proof scope and functional correctness.

## Findings requiring precision

### 1. The mixed quantum row shares one budget

**Verified discrepancy in the table.** `SOUNDNESS.md:76–77` carries forward `2^64` presignatures and adds up to `2^28` ordinary signatures. Line 83 substitutes `2^27` for the ideal-value variant. The two maxima cannot be used together in the named Lean results.

* `lean/Potluck/Spec/QuantumGame.lean:21–25` counts ordinary calls as `qs` and presignatures as `qp`. `lean/Potluck/Spec/QuantumSign.lean:185–188` puts `qp + qs ≤ 2 ^ 64` in `Faest.ForAllQSign`.
* `Faest.Tight.signNumbers : Faest.Tight.SignNumbers` is proved in `lean/Potluck/Tight/SignMain.lean:34–51`. `lean/Potluck/Spec/TightStatement.lean:114–128` further requires `qp + qs ≤ N` and `qs ≤ 2 ^ m`. The chosen-randomness row with `q = 2^25` uses `N = 2^64` and `m = 28`. Its comment explicitly says “in all.” `lean/Potluck/Spec/TightIdeal.lean:39–49` keeps that total and uses `m = 27`.
* [Scope.lean](Scope.lean#L22-L27) proves `Audit.fullPreBudget : ForAllQSign (fun _ _ _ _ qs qp => qp = 2 ^ 64 → qs = 0)` using the imported quantifier. [scope.log](scope.log) lines 3–4 give `false` for the two full allowances together and `true` after subtracting the ordinary calls from the presignature allowance.

**Suggested reading.** Allow at most `2^64` calls in total, of which at most `2^28` are ordinary signatures, or `2^27` for the ideal-value row. The printed endpoint with both maxima is outside these theorems. The checks establish only that the premises exclude it. They say nothing about the probability of forgery there.

### 2. “Any t and n” has a domain restriction

`SOUNDNESS.md:91–92` abbreviates the domain of the ideal-MPC reductions. `lean/Potluck/Spec/StaticStatement.lean:14–23` and `lean/Potluck/Spec/QuantumStatic.lean:74–83` require `n < 2 ^ s.params.lam`, fewer than `t` corrupt entries, safe codes for every identifier and a bounded forger. The adaptive quantifiers require `f < t` and the same size limit in `lean/Potluck/Spec/ThresholdStatement.lean:27–36` and `lean/Potluck/Spec/QuantumThreshold.lean:83–90`. The paper states `1 ≤ t ≤ n < 2^λ` and specifies distinct nonzero evaluation points in `potluck/tex/app-threshold.tex:61`.

[Scope.lean](Scope.lean#L6-L20) proves the size bound directly under the imported classical, quantum-static and adaptive-classical quantifiers. For EM-128f it checks that `2^128 − 1` passes that particular condition and `2^128` fails it. This is a summary omission, disclosed in the paper. It has no effect on the stated 3–63 party deployments.

### 3. Three distinctions that affect interpretation

* **What “message last” describes.** `README.md:48–63` and `SOUNDNESS.md:11,248` describe the Fiat–Shamir ordering. The ordinary signer `Ctx.sign'` also uses the digest in private coin derivation at H3 and H7, before presigning. `freshPresig` instead samples the root and salt independently. See `lean/Potluck/Spec/Scheme.lean:20–35,58–60,83–86,108–139` and `potluck/rust/docs/faest-prime.md:23–43`. The byte-level document discloses both paths.
* **What counts as single use.** `SOUNDNESS.md:170` uses message language. `lean/Potluck/Spec/Protocol.lean:311–335` checks equality of **digests** of complete requests with a common session identifier. It counts signatures on an actual message separately. The game includes the check in its win condition. `lean/Potluck/Spec/SingleUse.lean:15–38` distinguishes the digest and message premises, and `lean/Potluck/Spec/StaticStatement.lean:20–23,38–68` retains a collision term and gives the caller results. A deployment that enforces one message has a stronger operational rule. The proof does not make digest equality imply literal message equality.
* **What “correct” guarantees.** `lean/Faest/Spec/Statement.lean:108–115` and `lean/Potluck/Spec/Sanity.lean:25–41` count `none` as success for the verification implication. A signer returning only `none` would satisfy that implication in isolation. Separate existence and failure bounds exclude that interpretation for the modeled signers. `SOUNDNESS.md:199–217` explains the counter limit and the fixed-hash proviso.

I found no verified false core theorem, unresolved proof hole or demonstrated inconsistency of the advertised core hypotheses. The executable boundary checks concern the wording and theorem domains. They do not produce a cryptographic counterexample.

## What the proofs establish

### Names, signatures and quantifiers

The names in the prose usually denote **definitions of propositions**. For example `Faest.EufCma` is a `Prop`, `Faest.eufCma` proves it, and `Solution.v3_unforgeable` packages it with six other results. The wrapper has no explicit binders because the quantifiers are inside these definitions.

The [exact signature appendix](signatures.md) reproduces all 46 wrappers and their challenge bodies, each of the 263 component proposition bodies, shared quantifiers, principal premises, and the five Rust contracts. [exports.tsv](exports.tsv) maps each main proof to its exact source lines and statement. The [witness list](witnesses.tsv) and [proof locations](proof-witnesses.tsv) cover the remaining 256. [exports.log](exports.log) and [witness-probe.log](witness-probe.log) give Lean's own output. Here is the central example from `lean/Solution.lean:18–19`, `lean/Challenge.lean:101–102`, `lean/Faest/Main.lean:21–22` and `lean/Faest/Spec/Statement.lean:31–35,46–47`, with names shown in their original namespaces.

```lean
theorem v3_unforgeable : Challenge.v3_unforgeable :=
  ⟨eufCma, eufCmaMU, eufCmaPRP, eufCmaAES, chosenRho, Unmodified.sameBound, Unmodified.sameBoundChosenRho⟩

def v3_unforgeable : Prop :=
  EufCma ∧ EufCmaMU ∧ EufCmaPRP ∧ EufCmaAES ∧ ChosenRho ∧ Unmodified.SameBound ∧ Unmodified.SameBoundChosenRho

theorem eufCma : EufCma := fun s T b det hT A _ _ hA _ hη =>
  Rat.le_trans (advEUFWire_le det A) (euf_capped (faest_OK s T b hT) (adapt_bounded det hA) hη)

def ForAll (P : (s : ParamSet) → (C : Ctx) → (det : Bool) → C.WForger → (Tag → Nat) → Nat → Rat → Prop) :
    Prop :=
  ∀ (s : ParamSet) (T : Tables s.params) (skWithX det : Bool), (faest s T skWithX).TablesOK →
    ∀ (A : (faest s T skWithX).WForger) (q : Tag → Nat) (qs : Nat), (faest s T skWithX).WBounded A q qs →
    ∀ η : Rat, 0 ≤ η → P s (faest s T skWithX) det A q qs η

def EufCma : Prop := ForAll fun _ C det A q qs η =>
  C.advEUFWire det A ≤ C.eufBoundCapped (C.adapt det A) q qs η
```

The right side still contains advantages. To see the exact numerical dependency in a simpler form, `lean/Potluck/Spec/UnmodifiedClosed.lean:9–25` gives the same closed constants for v3 as `lean/Potluck/Spec/SingleClosed.lean:6–17` for FAEST′. For the latter, with `n = qs + qp ≤ 2^64` and every tag budget at most `Q`, the residual term inside the scaled sum is `c · (Q + 1024 · (n + 1)) / 2^λ`. Here `c` is 9 for EM and 25 otherwise. A second result uses 8 or 17 under a sum-of-budgets condition. Equal upper bounds do not establish that the two schemes have equal actual security.

### Main claim inventory

The references `R` and `S` in the two inventories mean `README.md` and `SOUNDNESS.md`. The [group index](groups.tsv) gives the precise `lean/Challenge.lean` and `lean/Solution.lean` lines for every result family.

| Claim and source lines | What is established and where it stops |
|---|---|
| Bit-level v3, VOLE correlation, degree-seven constraints, key law, tables, signature sizes. R5, 15–38, 219. S177–180, 242–246 | The 12 sets are enumerated in `lean/Faest/Spec/Instances.lean:6–39`. `ConstraintsExact`, `ConstraintsDegree` and `RegenTablesOK` are in `lean/Faest/Spec/Components.lean:42–67`. `KeyLoop` gives failure mass `4^(-n)` and the remaining key law in `lean/Faest/Spec/KeyLoop.lean:14–18`. `ParamsConsistent` checks the layout in `lean/Faest/Spec/Statement.lean:153–161`. The numerical and vector comparisons with other implementations are tests. |
| Correctness, failure and exact parsing. R31–36, 188. S199–217 | `Faest.correctness' : Faest.Correctness` and `Faest.signFails : Faest.SignFails` are in `lean/Faest/Main.lean:60–88`. The first v3 failure probability equals `(1 − pAdm)^(2^32)`. The any-call ROM bounds are at most `2^-3000` for v3 and `2^-2600` for prime. See `lean/Faest/Spec/NoCounter.lean:21–34`, `lean/Potluck/Spec/NoCounter.lean:12–18` and `lean/Potluck/Spec/Counters.lean:16–25,34–45,56–62,78–82,109–121`. A fixed hash needs the stated counter property for a no-failure guarantee. |
| Classical existential and strong forgery, chosen coins, resources. R117–147. S43–45 | `Faest.eufCma`, `Faest.sufCma` and variants in `lean/Faest/Main.lean:21–58` prove reductions. `lean/Faest/Spec/Wire.lean:35–44,70–90` checks the exact length and distinguishes a fresh message from a fresh message/signature pair. `ForAllRho` changes the forger interface. PRP forms impose a block inequality, and `EufCmaAES` excludes EM. See `lean/Faest/Spec/Statement.lean:31–73,84–103`. |
| Ideal-cipher bounds, multi-key loss, oracle separation. R149–158, 220. S46–57 | `lean/Challenge.lean:125–147` groups the classical and quantum ideal games, query lemmas and separation. `lean/Faest/Spec/Separation.lean:301–343,378–385` conditions the loss on the oracle model and budgets. It concerns a class of reductions. `lean/Faest/Spec/IdealForgery.lean:38–50` retains the public-key term even with an independent ideal generator. |
| Classical levels. R158–160. S47, 63 | `Faest.concrete : Faest.Concrete` and `Faest.preConcrete : Faest.PreConcrete` use `Generic` and `PreGeneric`. At 128 bits the cited `1/2`, `0.99` and `2^-44` rows require the numerical premises. See `lean/Faest/Spec/Levels.lean:38–80,84–121` and `lean/Potluck/Spec/Levels.lean:37–49`. The absent high-volume 128-bit PRP column is explicit. |
| Quantum forgery, strong forgery, repeated messages and deterministic variants. R162–184, 199. S45–49 | `Faest.qEufCma : Faest.QEufCma` and `Faest.qSufCma : Faest.QSufCma` use `QForAll`, `TablesOK`, `QBounded`, a mode-specific PRP condition, `0 ≤ η ≤ 1/8`, `Unguessable g` and `IsRoot rt`. The randomized result also takes a repeat bound. See `lean/Faest/Spec/QStatement.lean:54–81,182–205,233–254`, `lean/Faest/Spec/QSUF.lean:138–143`. The 128-bit exponents 50, 40, 29 assume the row advantages and cost model. H20 and H4 get extra calls. |
| FAEST′ strong forgery and binding. R48–69, 147. S63–70 | `Faest.preUnforgeable : Faest.PreUnforgeable` uses `ForAllPre`, `TablesOK`, `PreBounded` and nonnegative slack in `lean/Potluck/Spec/SingleStatement.lean:41–53,71–93`. `lean/Potluck/Spec/PreGame.lean:43–70` permits each issued index to finish once. `Faest.Binding.messageBound : Faest.Binding.MessageBound` covers arbitrary keys with H20 and H23 random. The exact bound is `λ q3 / 2^(λ+1) + q0² / 2^(2λ+1)` for the whole game, including both verifications. See `lean/Potluck/Spec/Binding.lean:21–40`. |
| Ordinary forgery, transfer to v3. S66–70, 122 | `PreToOrdinary` has a predictor term, positive `N` and `qs + qp ≤ N`, with four random hashes. `BlackBox.V3.ForgeryTransfers` uses a different five-random-hash model, `StemBound`, no presignatures, `N ≤ 2^63`, and per-stem and multiplier restrictions. See `lean/Potluck/Spec/BlackBox.lean:138–153`, `lean/Potluck/Spec/BlackBoxV3.lean:157–174`. |
| FAEST′ quantum levels. R171–184. S64–65, 72–83 | `ForAllQPre` requires `WtreeInjective`, valid tables, zero ordinary calls and at most `2^64` presignatures. Tight forms add irreducibility and unitary runs. `QSignNumbers` sets `qp = 0` for the ordinary-only 50/26 rows. `QPreNumbers` gives the single-key 44/38 rows. See `lean/Potluck/Spec/QuantumStatement.lean:61–77,111–117`, `lean/Potluck/Spec/QuantumSign.lean:185–196,255–274`, `lean/Potluck/Spec/TightStatement.lean:37–38,58–67,109–141` and finding 1. |
| Potluck with an ideal MPC, static and adaptive corruption, two-round signing and direct v3. R40–44, 71–77, 113. S87–95 | `Faest.Static.unforgeable : Faest.Static.Unforgeable` bounds a fixed-hash probability by presignature forgery, collision, PRF and `(3·check + round2)/2^λ` terms. `Faest.thresholdToPre : Faest.ThresholdToPre` uses a different PRF model. See `lean/Potluck/Spec/StaticStatement.lean:14–36` and `lean/Potluck/Spec/ThresholdStatement.lean:17–40`. Ideal-box ROM compositions have additional premises in `lean/Potluck/Spec/Statement.lean:17–20` and `lean/Potluck/Spec/QuantumStatic.lean:86–95`. Direct signing is static and classical in `lean/Potluck/Spec/UnmodifiedDirect.lean:259–270` and `lean/Potluck/Spec/UnmodifiedROM.lean:64–75`. |
| Single use, agreement, allocation and overlap. R84–94. S97–102 | `SingleUseDigests`, `SingleUseMessages`, `RulesSuffice` and caller forms distinguish required coordination from its enforcement. `lean/Rep3/Spec/Callers.lean:19–39,61–93` models persistent records and a session policy. `lean/Shamir/Spec/DeploymentPins.lean:109–114` has a rule implication. It does not supply a durable log implementation. |
| Active MPC with abort and completion. R105, 221. S108–111 | `Faest.Rep3.Three.secure : Faest.Rep3.Three.Secure` takes every program, choice and bound `B` with valid settings for each identifier. `lean/Rep3/Spec/Statement.lean:21–22` and `lean/Rep3/Spec/Worlds.lean:104–108` give both directions of probability comparison with error `170/2^128`. `Faest.Shamir.secureShamir : Faest.Shamir.SecureShamir` requires 3–63 parties and valid choices. `lean/Shamir/Spec/Concrete.lean:7–11` and `lean/Shamir/Spec/Worlds.lean:242–247` add the collision probability to `200/2^128`. `lean/Rep3/Spec/Completeness.lean:18–30` and `lean/Shamir/Spec/Completeness.lean:19–34` concern honest completion and stopping under delivery conditions. |
| Real MPC to a single signer. R113, 190. S112–114, 120, 149–153 | `Faest.Rep3.E2E.unforgeable : Faest.Rep3.E2E.Unforgeable` requires `D.Standard`, `D.ValidMenu L`, `A.Bounded qr qs` and `0 ≤ η`. `lean/Rep3/Spec/EndToEnd.lean:30–55`, `lean/Rep3/Spec/Composition.lean:26–43` and `lean/Rep3/EndToEnd/Final.lean:13–17` expose the construction. `Faest.Shamir.E2E.unforgeable : Faest.Shamir.E2E.Unforgeable` uses `(D.running L).Standard`, `D.ValidMenu L` and the analogous bounds. `lean/Shamir/Spec/Composition.lean:18–36,65–82` includes `records = false`, `corrupt.length < t ≤ d+1`, `2d < n`, distinct stream IDs and an extra hash term. Both games filter on single use at `lean/Rep3/Spec/RealGame.lean:279–280` and `lean/Shamir/Spec/RealGame.lean:250–251`. Adaptive bounds sum guesses, four for Rep3 and a growing set for Shamir. S120 reports when this is numerically uninformative. |
| Listings, schedules, key generation, stream lengths and pricing. S110–116, 168, 195–210 | `lean/Challenge.lean:241–243,262–276,293–295,309–315` groups these results. Explicit deployments use SHAKE128 for H5. See `lean/Rep3/Spec/FromOrdinary.lean:239–247` and `lean/Shamir/Spec/Menus.lean:47–57`. The short-stream examples assume specified layouts, batches, checks, packing and injective counters. `lean/Rep3/Spec/IdealStreams.lean:35–41` is a separate classical ideal-cipher comparison. The estimates for actual AES require A7. |
| Mixed-oracle composition and worked 2-of-3 example. R160, 190. S117, 122–127 | `Faest.Rep3.E2E.fromOrdinary : Faest.Rep3.E2E.FromOrdinary` uses valid tables and `WtreeInjective`, and the numerical version takes the PRP premise plus `N ≤ 2^32`. See `lean/Rep3/Spec/FromOrdinary.lean:127–153`. `Faest.Rep3.E2E.e2eExample : Faest.Rep3.E2E.Example` requires EM, a request budget of `2^64`, `qs + D.qp ≤ 2^32`, per-listing bounds, `n · (D.qp + 1) ≤ 2^54` and four numerical assumptions. The exact conclusions are `30.03 / 2^48` and `37.03 / 2^48`, with respective single-signer coefficients 28 and 35. See `lean/Rep3/Spec/Example.lean:13–37`. The second coefficient is argued. `lean/Potluck/Spec/Levels.lean:42–63` gives separate ROM results. |

### Claims with other kinds of evidence

| Claim and source lines | Evidence boundary |
|---|---|
| Extraction without rewinding, comparisons to specification proofs, barrier to direct preprocessing, fault and misuse observations, signer recommendations. R10, 38–44, 67–69, 125–145, 192–201. S49, 52–53, 221–223 | There are formal security reductions and resource counts. The paper's comparison, four claimed repairs, timing, fault behavior and misuse demonstrations have separate paper or test status. The games assume a single parameter set and correct key association. The secret-randomness variant has its own conditional quantum row. |
| Costs, latency, storage and deployment. R7–9, 44, 96–109, 222. S134–139 | The reported 0.10 s two-round online result versus 3.9–5.2 s direct, less than 2% single-signer difference, bandwidth, batching, compact storage, secret erasure and implementation comparisons are measurements, tests or deployment guidance. No timing, rollback resistance, secrecy of backups or universal erasure theorem follows. |
| UC, key import inside MPC, resharing, smaller committees, direct signing with the real MPC, ownership and quantum variants. R190. S118, 221–223 | The note places these outside its main Lean guarantees. The proved fixed-hash reduction for dealt keys presupposes the specified setup. |
| Five Schnorr analogues. R203–213. S143–145 | Extractable votes, restricted adaptor signatures, commitments in public keys, sign-to-contract and joint signatures are paper arguments and prototypes. The security considerations, strengthened assumptions, sizes, attempt counts, expected limitations on key aggregation and derivation are outside the 519 statements. |
| Model fidelity, tests and mutation results. R13, 188, 219–222. S185–195, 234–260 | The links to standards and external game definitions depend on the referenced notes. Reference signatures, negative vectors, Rust transcript replays, hardware tests and surviving mutants are empirical evidence. Reported counts include 36 v3 vectors, 33 signing runs, 176 Rep3 and 218 Shamir replays, 35 surviving specification mutants and 451 surviving buildable Rust mutants. I did not rerun those campaigns. |

## Assumptions and disclosure

The authors separate assumptions from trust in tools at `SOUNDNESS.md:15–26,155–181`. I found the main disclosures candid. Many assumptions enter as terms on the right-hand side. A valid inequality can exceed one and give no useful guarantee.

| Basis | Formal role and disclosure |
|---|---|
| A0, A1 | Public-key one-wayness for classical results, pseudorandomness for quantum ones. S159. `lean/Faest/Spec/Levels.lean:63–80`, `lean/Faest/Spec/QGames.lean:61–66`. |
| A2, A2* | Hashed-IV multi-key security or hiding of unopened leaves across trees. The ideal side can receive multiplicative slack. Typical classical level slack is `2^-10`, tight presignature tree slack is zero. The alternative single-key loss grows with volume. S160 and `lean/Faest/Spec/Statement.lean:21–26`. |
| A3, A4 | EM commitment uniqueness in the stated game, plus tree second-preimage resistance for strong forgery. S161–162 identifies efficient falsifiability and the difference from the paper's weaker quantum form. The uniform-adversary caveat is explicit in `lean/Faest/Spec/QStatement.lean:24–29`. |
| A5 | Worst-case first-correction point probability for every IV and value, `lean/Faest/Spec/QGames.lean:84–89`. It enters quantum v3. `Faest.qHypotheses` proves the permissible value 1 and root existence, not the small values behind headline rows. S163, 252 and `lean/Faest/Spec/QStatement.lean:18–24,147–149` disclose this. |
| A6, A7 | SHAKE PRF and collision terms plus many-key AES-CTR pseudorandomness, with stream restrictions and typical slack `2^-11`. S167–168. A PRF may instead be idealized in particular games. |
| A8, A9 | Ideal private authenticated channels, consistent identities and controlled single use. S169–170, 221. The code's external log is supplied by deployment. Records and rule choices must survive failures. See R88–92. |
| ROM, QROM, ICM and cost | `lean/Faest/Spec/Prob.lean:1–20` uses finite program trees, uniform finite choices and unbounded intervening computation. `lean/Faest/Spec/QProb.lean:5–33` uses finite rational registers and contractions, allowing lost mass. Signing calls are classical. Domain tags are built into the oracle, with no sponge term. Quantum memory, oracle and prover costs differ from conventional elapsed time. The ICM averages over ideal ciphers or bounds exceptional ones. S37, 55, 178, 193, 238–244 and R176–184 explain these choices. |
| T1–T6 | Kernel and standard axioms, accuracy of formal statements and dependencies, efficiency read from algorithms, table provenance, compiler for executed tests, and Rust translation semantics. S176–181. The code/listing differences in products, check scheduling, masked layers, layouts and unlisted steps are explicit at S225–232. |

**Composition is the most important limit.** In `lean/Rep3/Spec/Composition.lean:35–40` and `lean/Shamir/Spec/Composition.lean:28–33` the single-signer term is `probWith D.H ...`. In `lean/Potluck/Spec/SingleStatement.lean:77–78` it is `probROM ...`. A bound averaged over a random oracle does not supply the fixed-function premise for SHAKE. The main chain therefore stops here, as `README.md:13,190` and `SOUNDNESS.md:5–9,147–153` say. The separate three-party, static, classical bridge still needs ordinary FAEST′ security with seven hashes fixed.

**Non-vacuity checks.** `Faest.regenTablesOK` and `Faest.regenTablesInjectiveIrreducible` cover the regenerated tables for each set and both key interpretations (`lean/Faest/Components.lean:74`, `lean/Potluck/Tables.lean:6–7`). `Faest.winnable` shows the game admits success (`lean/Faest/Main.lean:90–98`). `ConcreteHypotheses` is existential, with a zero-query witness (`lean/Faest/Spec/Levels.lean:117–121`, `lean/Faest/Proof/LevelsIdle.lean:183–189`). `ExampleHypotheses` uses an adversary outputting no signature, and `ExampleNeedsAssumed` tests a weakened coefficient (`lean/Rep3/Spec/Example.lean:39–49`). These checks support consistency in limited cases. They do not validate all the numerical premises together for an arbitrary active adversary. S250–252 flags missing witnesses. The automated constructibility check does not decide arbitrary logical satisfiability.

## Rust refinement status

**Source-inspected, build unverified here.** `SOUNDNESS.md:129–141` qualifies “all inputs.” The type `FaestRefine.Set` has four 128-bit constructors and `Gives` uses the modeled SHAKE function (`lean/ties/FaestRefine/Spec/Statement.lean:13–25`).

| Exact theorem signature in namespace `FaestRefine` | `lean/ties/FaestRefine/Main.lean` | `lean/ties/FaestRefine/Spec/Statement.lean` and conditions |
|---|---|---|
| `verifies : Verifies` | 8–14 | 31–34. Matching set and scheme, typed key input and arbitrary message and signature slices. |
| `generates : Generates` | 28–43 | 46–50. Supplied key material and x, rejection or valid pair and encoding. |
| `signs : Signs` | 45–48 | 40–41, 52–60. Valid pair, supplied randomness, key hashed without x. A missing signature maps to panic. |
| `signsWithCoins : SignsWithCoins` | 50–56 | 68–71. Prime variant only, valid pair, specified digest and supplied coins. |
| `signaturesVerify : SignaturesVerify` | 58–74 | 63–65. Both key construction and signing returned success. |

`lean/ties/README.md:15–25,43–47` excludes random-coin wrappers, hardware implementation of primitives, erasure, compiler equivalence and resource exhaustion. T6 includes Charon, Aeneas, modeled tf-core functions and external operations. `lean/ties/lakefile.toml:8–19` needs the local Aeneas library. The shipped record `results/check-full.txt:138–151` inside the **source note** reports prior successes. Those runs are separate from this audit.

## Verification record

I copied `lean/`, the relative standards dependency `../000014-standards/lean/` and the Rust fixture tree to the same layout under `work/notes/`. The [inventory](inventory.tsv) lists every Lean file with its SHA-256, line count, declaration counts, imports and markers. [inspect.py](inspect.py) asserts byte equality with the copied inputs. I used the pinned toolchain and a clean build directory. These are excerpts from the actual outputs, with `OUT` denoting the results directory above.

```text
$ cd "$OUT/work/notes/000006-faest/lean"
$ lean --version
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
$ lake --version
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ LEAN_NUM_THREADS=5 lake build Solution
Build completed successfully (1094 jobs).
$ LEAN_NUM_THREADS=5 lake build Faest Potluck Rep3 Shamir Solution Test
Build completed successfully (1150 jobs).
$ lake env lean "$OUT/Exports.lean"
Solution.v3_unforgeable : Challenge.v3_unforgeable
'Solution.v3_unforgeable' depends on axioms: [propext, Classical.choice, Quot.sound]
Faest.eufCma : Faest.EufCma
'Faest.eufCma' depends on axioms: [propext, Classical.choice, Quot.sound]
$ lake env lean "$OUT/Witnesses.lean"
Faest.polyProduct : Faest.PolyProduct
'Faest.polyProduct' depends on axioms: [propext, Quot.sound]
$ lake env lean "$OUT/Scope.lean"
true
false
false
true
$ lake env lean "$OUT/WireChecks.lean"
'Audit.parseSome' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.badLength' depends on axioms: [propext, Quot.sound]
```

[Build](build.log), [all Lean targets](full-lean.log), [setup](setup.log), [scope](scope.log) and [wire checks](wire.log) all returned 0. [all.log](all.log) records the first broader build attempt. My initial copy lacked `potluck/rust/crates/tf-shamir/tests/tables.txt`, read by `lean/Shamir/Test/Tables.lean:27`. Lean emitted a secondary `sorryAx` diagnostic while reporting that missing input. After copying the original fixture tree unchanged, the guard and build passed. There was no edit to the test or its expected data.

### Axioms, reachable code and checks against the repository manifest

[Exports.lean](Exports.lean) and [Witnesses.lean](Witnesses.lean) check the individual proof terms against their expected propositions, print the definitions and run `#print axioms`. [axioms.tsv](axioms.tsv) identifies the output line for each checked declaration. [summary.log](summary.log) covers 565 axiom reports, including the 46 wrappers. 512 use all three standard axioms, 47 use only `propext` and `Quot.sound`, 3 only `propext`, and 3 none. I found no additional axiom. The 519 count follows `check.sh:21–25` and `lean/claims.txt:1–8,35–217`. The 631 lock entries count grouped claims and additional checks differently.

[markers.tsv](markers.tsv) and [inspect.log](inspect.log) record a lexical scan excluding strings and comments. There were zero `sorry`, `admit`, `sorryAx`, declared `axiom`, `native_decide`, `bv_decide` or `skipKernelTC` hits. The scan found 16 source `#print axioms` commands, including guarded checks at `lean/Rep3/Protocol/Main.lean:19` and `lean/Shamir/Protocol/Main.lean:29`.

* Eight `partial` declarations occur in `lean/Test/Potluck/Common.lean:14`, `lean/Test/Potluck/Game.lean:13`, `lean/Test/Potluck/Party.lean:57`, `lean/Test/Prims.lean:117`, `lean/Test/QTape.lean:7`, `lean/Test/Replay/Signing.lean:27,40` and `lean/ties/test/Reach.lean:8`.
* Five unsafe implementations and their replacement annotations occur at `lean/Test/Potluck/Game.lean:32,37` and `lean/Test/Replay/Memo.lean:10–36`. The two `extern`/`opaque` declarations are at `lean/Test/Replay/Memo.lean:38–39`. A test command at `lean/ties/test/Run.lean:109` checks model coverage. None belongs to the local `Solution` source import closure.
* `lean/basis.txt:2` lists the core opaque `String.Internal.append` used in a panic message. `lean/ties/basis.txt:1–2` also lists platform width. An opaque function in the imported runtime and an added logical axiom are different issues.

I ran the repository's shared scanner and built-in kernel replay from a copy. On this macOS host the Python launcher failed raising its stack limit. I disabled only that launcher line in the copied `tools/lean/note.py:11`. See [startup diagnostic](scanner-startup.log) and [one-line diff](scanner.diff). No Lean scanner, replay source or proof was changed. The compiler cache and temporary directory were routed into the output tree.

```text
$ export XDG_CACHE_HOME="$OUT/cache" TMPDIR="$OUT/tmp" PYTHONDONTWRITEBYTECODE=1
$ JOBS=4 LEAN_NUM_THREADS=5 python3 "$OUT/work/tools/lean/check.py" audit basis built spec lock
PASS audit: 1142 modules, 48609 theorems; listed: 1 statement opaque
PASS basis: listed: 258 statement count, 5 statement ends, 22 statement shown
PASS built: 260 types; listed: none
PASS spec: 191 modules; listed: 1 module entry, 14 module instance, 38 module syntax, 2 module unreached, 9 statement search
PASS lock: 631 statements, 21991 lines of definitions under them
$ JOBS=5 LEAN_NUM_THREADS=2 python3 "$OUT/work/tools/lean/check.py" replay --passed "$OUT/cache/replayed"
PASS replay: 1142 modules
```

[validation.log](validation.log) and [replay.log](replay.log) include the results. The module count includes dependencies. I did not repeat the secondary con-leche and nanoda checks reported at source `results/check-full.txt:134–151` or the full multi-language `check.sh full` campaign (`check.sh:76–116`).

### Additional checks and limits

* **Simplification.** [WireChecks.lean](WireChecks.lean#L6-L20) gives a slightly shorter variant of `Signature.parse_eq_some` from `lean/Faest/Proof/Wire.lean:45–53` using the preceding round-trip lemma and the surjectivity result in `lean/Faest/Proof/Encode.lean:229`. The second theorem proves rejection for both formats under just the wrong-length hypothesis. Neither requires the security reductions. I found no dramatic simplification of a main proof. The short `Solution` proofs and final composition steps rely on already proved lemmas.
* **Generated tables.** I ran `python3 "$PROJ/Test/gen_tables.py"` and `python3 "$PROJ/Test/gen_tablesok.py"` in `regenerated/` with the supplied `tables/`, where `PROJ` is the copied Lean root. All 17 generated Lean files matched the originals with `cmp` ([tables.log](tables.log)). This verifies reproducibility from those JSON inputs. It leaves the JSON-to-external-standard comparison open.
* **Rust sources.** `bash lean/ties/translate.sh --sums lean/ties` failed on BSD sed at `lean/ties/translate.sh:19`. I inserted a command terminator in the copied script ([diff](translate.diff)) and ran its read-only `--sums` branch against the original paths. It exited 0. [rust_sums.py](rust_sums.py) also reproduced all 17 normalized hashes ([rust_sums.log](rust_sums.log)). This checks the recorded source inputs only. The stated platform in `REQUIREMENTS.md:3–9` is Linux.
* **Rust proof build.** `cd "$OUT/work/notes/000006-faest/lean/ties" && lake build` exited 1 with `error: aeneas: package directory not found` at `../../../../tools/aeneas/library`. `git ls-remote https://github.com/AeneasVerif/aeneas HEAD` returned `Could not resolve host: github.com`. See [ties.log](ties.log) and [dependency.log](dependency.log). No axioms or typechecking verdict for the separate project are inferred from the source checks.

The resulting assessment is strong evidence for the checked formal implications. Applying them to deployed SHAKE, actual AES, persistent caller state, compiled Rust or the paper's running-time estimates requires the additional evidence identified above.
