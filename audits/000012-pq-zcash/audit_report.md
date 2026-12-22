# Lean 4 claim-vs-proven audit of 000012-pq-zcash

**Verdict.** The local checks support the stated mathematical results for the selected models. I found **one reproducibility issue affecting two archived records**. The repository’s checker cannot associate the saved full or timing run with this checkout. I found no demonstrated false Lean theorem, undisclosed proof hole, or contradiction in the audited headline hypotheses.

**Scope.** I scanned all 9,659 Lean files and mapped every one of the 410 named claim entries. I independently typechecked 257 files from this note plus 12 dependencies from note 000014. I checked the elaborated types and axioms of 54 declarations, including 35 named claims. **The logged 111-bit theorem, both full validator proofs, the 128 kB validator, the sponge and signature lower bounds received source review only.** The whole corpus did not receive a fresh kernel replay. Neither the source scan nor this sample establishes global axiom purity, consistency of every premise set, or the security of any implementation.

| Item | Location |
|---|---|
| Source root for all note citations | `<repo>/notes/000012-pq-zcash` |
| Git revision | `a9d52cd52f439085d5bcb306a8c318cd258878e9` |
| Output root | `<audit_root>/megaswarm/000012-pq-zcash/results/` |
| Exact source signatures and surrounding binders | [signatures.md](signatures.md) covers 400 theorem entries and 10 aliases including their targets. Names recur across variants. |
| Locations and hypothesis references | [exports.tsv](exports.tsv) gives the manifest line, build unit, module, fully qualified name, lock line and source line. [exports.json](exports.json) also includes named witness excerpts. |
| Local kernel evidence | [axioms.tsv](axioms.tsv) points to the complete `#check @name` and `#print axioms name` outputs in [probes/](probes/). [quality.log](quality.log) verifies the source inventory and clean Git status. |
| Whole-tree inspection | [files.tsv](files.tsv), [tokens.tsv](tokens.tsv), [scan.log](scan.log), [summary.log](summary.log), [plan.log](plan.log) |
| Reproduction | [commands.md](commands.md) gives commands, logs and limitations. Paths starting with `../../tools` below resolve from the source root. |

## 1. Verified finding concerning archived evidence

**The full and timing records have different input digests in this checkout.** Each has a historical PASS verdict. I independently recomputed the declared file sets with the repository’s `record.digest` and ran its own command naming the full record. The note had a clean working tree. Comparing the full record’s selected note files with tracked paths after exclusions found no missing or extra paths ([differences.log](differences.log)).

| Record and input specification | Stored digest | Recomputed digest | Scope |
|---|---|---|---|
| `results/check-full.txt:1–2` | `0b1d27acbf0fb1e8` | `36be2dea792c01b9` | 17,585 inputs including 9,718 Lean files. Same result on Python 3.12 and 3.15. |
| `results/check-timing.txt:1–2` | `b00734f80115b2d3` | `7d84fc5fee4d2e96` | 398 inputs, none Lean. |

From the source root, with temporary data directed to the output folder, the command `python3 -B ../../tools/check/record.py check check-full` exited 1. The paths in parentheses are abbreviated below. The complete diagnostics are in [official-record.log](official-record.log) at lines 1 and 104–106.

```text
results/check-timing.txt was made from other files (…)
results/check-full.txt was made from other files (…)
COUNT 104 records
exit=1
```

The other 102 records printed `holds`. See [record.log](record.log), [record312.log](record312.log) and [timing.log](timing.log). The algorithm normalizes known source formats, excludes most prose and results, and truncates the aggregate digest to 16 hexadecimal characters (`../../tools/check/record.py:65–107,130–141`). The comparison at lines 197–212 makes a top-level `record: check` mismatch fatal only when named. `check.sh:22–26,40–45` does not explicitly name `check-full` or `check-timing` in its ordinary list. This explains why an ordinary records pass need not attest those two files. The general rule is documented in `../../tools/check/README.md:51–53`. The specific mismatch is absent from `SOUNDNESS.md:241–255`.

**Consequence.** `results/check-full.txt:695–710` reports 11,755 modules, 456,454 theorems, 1,023 locked statements, replay and checks by con-leche and nanoda. Those are historical results. The mismatch does not identify any changed Lean file, a fault in a proof, or the cause of the difference. The record covers many non-Lean inputs. `SOUNDNESS.md:255` discloses reuse of earlier results. To restore assurance, rerun the stages on a clean pinned checkout, preserve per-stage input manifests, and explicitly check both top-level records.

## 2. What was proved and checked locally

“Local” below means the copied Lean source and its import closure compiled with Lean 4.34.1. For the named results here the probe outputs also give their elaborated types and axiom lists. The appendix preserves source syntax, including implicit section context, rather than guessing which contextual variables Lean generalizes.

### Commitment, key and delivery lemmas

* **Balance.** `lean/commitments/lattice-value-commitment/LatticeCommitment/Balance.lean:19–25,177–178` gives the following exact declaration header in namespace `LatticeCommitment`.

```lean
theorem balance (hW : p.NoWrap q) (hX : β ≤ p.X) (B : Bundle ι V q) (h : B.Valid K p) :
    (B.leaves.map (·.1)).sum = B.b ∨ ∃ y ∈ B.differences, SolvesSIS K p.N y
```

  The range condition is `(p.N + 1) * p.X + (β + 1) * p.kb < q`. Valid bundled witnesses and an additive key map enter the statement. The second disjunct remains possible in the theorem. In `LatticeCommitment/Hiding.lean:272–276`, `LatticeCommitment.hiding_parts` bounds distance by `G.budget s * (δ K σ + τ)` given a smoothing inequality, sampler, nonnegative tolerance and conditional laws. `SOUNDNESS.md:35–36` separates these from the paper games for balance, hiding and atomicity.
* **Shifted keys.** In `lean/keys/list-rejection-signature/WeightTest.lean:45–53,156–157,389–404,457–460`, `ListRejectionSig.ListSignerMasking.ListTrial.missing_mass` assumes `t.OK`, including normalized laws, nonnegative weights and positive denominators. `ListRejectionSig.ListSignerMasking.Round.simulator` assumes `CondC` at every state and nonnegative payoffs, and charges a multiplicative loss raised to the number of steps. `ListRejectionSig.Fork.fork17` in `IidFork.lean:263–269` assumes a probability law, a bounded index set, positive bounds, a norm bound, a relation and a uniform probability bound. These finite lemmas do not supply the complete two-signature security games (`SOUNDNESS.md:37–38`).
* **Diversified KEM.** `DiversifiedKem.dec_correct` in `lean/delivery/diversified-kem/Code.lean:109–112` requires `Pos4` and returns two decoder identities. `DiversifiedKem.good_accepts` in `Scheme.lean:75,131–136` uses an abstract commutative ring, additive equivalence and oracles. It requires zero seed bits from index 247, a matching lift of the noise at all 256 coordinates and `Small4 256 (2 ^ 32 - 2 ^ 12) N`. It concludes successful decapsulation of that encryption. No bound on the chance of those noise conditions is implicit in the conclusion. The security games remain on paper (`SOUNDNESS.md:39–40`).
* **Gaussian sums.** `lean/shared/gaussian-sums/DiscreteGaussianTails.lean:27,170,233,246,266,280` gives `IntegerGaussian.smooth` and `LatticeThetaSums.poisson`, `smoothL`, `coset_le`, `tail` and `lam1`. The multivariate statements use a positive definite Gram matrix. See [their exact types](probes/commitments.lattice-value-commitment.DiscreteGaussianTails.txt). The ideal and mixture extensions at `lean/shared/gaussian-sums/README.md:13–29` were outside this build.

### Polynomial multipliers and the one-run lift

`lean/short-proofs/reed-solomon-polynomial-multipliers/Statements.lean:25–43` proves `PolyMultLevels.basic_uniform_form` and `PolyMultLevels.basic_powers_form`. Both need field and algebra structure, finite sampling, a basis, `1 ≤ k` and `k + 2 * r + 1 ≤ As`. Powers also requires `1 ≤ w`. The powers common-denominator clause needs `IsLagrange Xb ∨ k + 3 * r ≤ As`. This is inside `Basic`, so dropping it from a natural-language reading would strengthen the result. See `PolyMultipliers/TestDefinitions.lean:13–14,42–50,72–78` and `lean-index.md:31–33`.

* `TowerLevels.plain_power_bound` in `lean/systems/trusting-proximity-bound/PowerBound.lean:10–19` states the counting bound with both threshold inequalities, linear independence and degree limits. The source also provides nontriviality tests at lines 49–66, 71–85 and 88–94. All four declarations passed.
* `PolyMultLevels.compiler_rbr_knowledge` needs a solver, the first-round denominator bound, `SoundForFractions` for every challenge and state, and the last-round bound (`Statements.lean:380–392,403–407`). `PolyMultLevels.noninteractive_arg` needs knowledge, offset membership, a format, `Proto.Ground`, and an adversary with `adv.Bound n`. Its upper bound is `n * ε + 3 * n ^ 2 / (2 * Fintype.card Lab)` over a uniform function (`Statements.lean:954–968`). The test alone does not imply hiding or the soundness of a full proof stack.
* `PolyMultLevels.example_witness` constructs data at the example sizes including 230,685 domain points, a 106-element basis and injective 18-bit paths (`ExampleCommitment.lean:169–173`). The parameterized `example_noninteractive` at `Statements.lean:1373–1388` and `example_binding` at `ExampleCommitment.lean:48–57` passed too.
* `OneRun.one_run_lift` in `lean/quantum-proofs/one-run-lift/LiftStatements.lean:8–16` gives one distribution over classical strategies for a fixed attacker and turn bound, uniformly over games respecting that bound and transcript events. It uses finite questions and finite nonempty answers. `OneRun.chain_lift` at line 31 requires a `Chain T T' B`. The oracle variants at lines 47–62 distinguish strategies that know a table. `README.md:58` is a summary of a restricted transfer principle.

### Recursive rules and lattice-node rules

The following two local checks show the difference between a rule theorem and extracting the data to which it applies.

```lean
theorem Ok.ledger {lv vs Z M} (c : Cx o P D) (H : F.Ok Sg D lv vs Z M) : F.Ledger Z M
```

`LedgerRules.Safe.Fam.Ok.ledger` is in `lean/shared/recursive-ledger/LedgerRules/SafeNode.lean:5–23`. `Cx` requires clean calls, numerical injectivity and enabled checks (`SafeOpen.lean:151–155`). `Fam.Ok` includes witnessed bodies and anchors, a run, agreement of actions, leaf provenance, mint constraints, ordering, unique coins and coverage of tree and file calls (`ParamSchedule.lean:35–47`). `Ledger` includes balance, provenance, uniqueness and a supply identity. `LedgerRules.Safe.Fam.authority_seats` additionally needs a witnessed authorized block, cell membership, spend flag, key and policy calls and matching commitments (`JoinedClauses.lean:26–32`). Its verification predicate is a parameter. The locally checked `LedgerRules.Safe.Demo.Standard.ledger_std` gives a witnessed chain with seven blocks, one mint and a spend (`StandardClosedExample.lean:70–74`). This rules out empty premises for that instance.

```lean
theorem main_supply {K : Chain E} {cn : F} (A : Accepted K cn) (H : Hyp E cn) (φ : Filing K (A.ledger H))
    {n} (hn : n ≤ A.N) : -∑ k ∈ range n, ((A.B k).vbal + (A.B k).fee) = (A.ledger H).unspent n
```

`LatticeNode.main_supply` in `lean/systems/lattice-node-design/LatticeNode/Sighash.lean:152–154` uses `Hyp` (nonsquare and tag separation, `Evidence.lean:9–12`), `Accepted` (typed data, ranges, anchors, root and mint evidence, `StampPremises.lean:60–87`) and `Filing` (coverage, ordering and uniqueness, lines 17–25). `LatticeNode.Accepted.no_double_spend` needs both spends to have matching commitment **and** epoch (`StampPremises.lean:115–119`). `LatticeNode.main_authority` assumes digest binding, a matching note and a spent position. `Account.euf` already connects an unleaked key’s valid signature to a device screen, and `few` bounds leaked keys below threshold (`Sighash.lean:40–57,130–133`). The model has no folding extractor.

`LatticeNode.Pasta.pasta_instance` and `LatticeNode.LongRun.long_run` both passed. They use tables of the calls in their respective runs (`PastaInstance.lean:4–7,438–449` and `LongRun.lean:4–6,637–643`). They witness meaningful premises in those models without validating the deployed primitives.

## 3. Claims reviewed at source level

### Logged supply bound

`README.md:43` and `SOUNDNESS.md:6,85–93,118–123` distinguish the idealized model from Theorem A for the written design. The Lean model supports a *conditional classical query bound*. Its applicability depends on the model and numerical premises below. The result for the merged model is separate from both first-stage byte validators.

* `lean/systems/logged-ledger-theorems/Join/Statements.lean:149–153` exports aliases. Their targets are `LoggedLedger.stage1_tied` and `LoggedLedger.WideNodeRig.Rig.both_tied` in `Join/TiedBounds.lean:14–15,27–37,40–56`. The exact headers including section binders are in [signatures.md](signatures.md) under those names. The TiedBounds file at lines 19–24 defines a reader with a `safe` field at error `1 / 2 ^ 133` and provides a table reader.
* Stage 1 requires a built, framed kit with `r.Holds` and `r.K = 0`, no approvals on the typed identifiers in the stated premise, a `Told` game, `Closer` and reader, a listed row `c`, `T ^ 10 ≤ 2 ^ c.bits` after casting, `X.Fd ≤ 8 * T`, the flat `Hyp` and a short-collision probability bound. `Join/SheafStubBound.lean:195–206` sets the first row to 1202 and level 1/2. `Join/SheafBounds.lean:122–128` shows that `Hyp` includes budgets and bounds on the probabilities of specified events in terms of mean work.
* Stage 2 requires `r ∈ srows`, `Both`, consistent node kinds, `Parsed`, `Side`, `Told`, `Closer` and a reader. Its last lines are worth reading literally.

```lean
    (n : ℝ) ^ 10 ≤ 2 ^ r.bits → N ≤ 2 ^ 46 → X.Fd ≤ 8 * n → let Γ := (X.bare.reading ρ.seals Θ.call).game
    (Γ.ledgerGame.use.Hyp X.Q n N (r.W (cutBytes V)) fun k => r.W (D.w.width k)) → Γ.M.law.P Γ.ledgerGame.ShortCol ≤ r.ch * n / 2 ^ 127 →
    X.p.val (fun _ => G.μ) (fun tr o => ind (X.bare.Broken tr (Θ.seals.v9 (tr ∘ Θ.call) id o))) (fun _ => none) + 1 / 2 ^ 69 ≤ r.level
```

  `Join/CoverBound.lean:84–101` includes `Q ≤ T`, the field and item budgets, positivity and four explicit success-vs-work inequalities. They are assumptions about particular computations. `Join/SealRows.lean:7,13` includes the row with bits 1111 and level 1/2. At `n = 2 ^ 111` the tenth power is `2 ^ 1110`. Adding the positive slack `1 / 2 ^ 69` on the left gives a strict margin. Likewise `1200 ≤ 1202` for stage 1. This arithmetic checks how the thresholds follow from the statements.
* `LoggedLedger.WideNodeRig.Rig.both_unsized` (`Join/TiedBounds.lean:63–79`) removes the fixed item cap for the specific row and `n ≤ 2 ^ 111`. It still has a query budget, field bound, conditional work premise at `8 * n` items, and short-collision premise. Byte-answer variants appear at `Join/RefusedChallenges.lean:395–430` and fixed-reader variants at `lean/systems/logged-design-premises/Checks/ReadBounds.lean:90–116`.
* `notes/systems/logged-design-premises.md:169–195` describes the simplified validator, counted runs, earlier answers quoted, depth at most 16, circuit, reader, format, size and collision conditions. `lean-index.md:163–167` explicitly discusses decoder choice. `GroupKit.paid_120` and `MergedToy.paid_111` in `lean/systems/logged-design-premises/PayingToy/PaidClosedCase.lean:79` and `MergedToy/MergedClosedCase.lean:99–106,146` are toy instances. They do not certify the real circuits or an efficient implementation.

The written-design figures of 120/111 for inflation and 114/111 for theft and freezing are paper claims. `SOUNDNESS.md:86,92,109` fixes the victims, one genesis record and key budget for that comparison, distinguishes the adaptive 94-bit case and adds decryption failure for lost outputs. A level is a guarantee under hypotheses, with no measured runtime implied.

### Validators and recursive composition

| Export and exact top-level type | What is inside the type |
|---|---|
| `ByteValidator.supply : Supply theV ∧ Level theV`, `lean/systems/lean-supply-reduction/Validator/Main.lean:13–21` | `Validator/Statement.lean:140–152` includes deterministic backing, a bound with reruns and two collision terms, then `T ^ 10 ≤ 2 ^ 1202`, `2 ^ 140 ≤ N` and both price inequalities imply `broken … ≤ 1 / 2`. The exported inequality is non-strict. The stronger numeric intermediate appears in `Validator/ValidatorProofs/Join.lean:260–269`. One proof type and no upgrades. |
| `ByteValidator.joined : Joined theZ`, `lean/systems/lean-validator-trust/Acceptance/Main.lean:6–11` | `Validator/Statement.lean:168–175,198–226` bundles `Apart`, `Few`, `Reals`, `Always`, `Listed`, `Calls`, `Plain`, `Bounds` and `Takes`. Pricing includes a tape-size requirement. The 114.2-bit test uses `U ≤ 2 ^ 100` and subtracts `X.gaps + M * U / 2 ^ 119` before bounding the result. Four gaps remain. `Takes` concerns one payment conditional on readiness and setup. Upgrades and up to two proof types per branch are the stated scope (`SOUNDNESS.md:88,93`). |
| `ReadStatement.mainClaim : MainClaim theR`, `lean/systems/recursive-design-theorem/Proof/MainTheorem.lean:17–25` | `Statement/KeyedStatement.lean:82–105,138–143` gives `Finite (Ciph × W) ∧ ShortLists V ∧ Low V ∧ Few V ∧ Step V ∧ End V`. `Step` counts bad cipher/key pairs under a uniform key, with bound factor `Q / 2 ^ 120 + Q ^ 2 / 2 ^ 240` and acceptance on logged calls. `End` requires `N.Fits`, `Ext` and `Owed`. A finite list of satisfying witnesses for the real calls is supplied. The two parts remain separate. `Plants/ValidatorPlants.lean:27–31` proves `deposit_free` at the lane rule. Funding is external. |

The 81 kB route uses `PlainRecursion.fin` and `PlainRecursion.finB` (`lean/systems/recursive-machine-checks/PlainWords/BytesToStatements.lean:10–13,21,38–39,47–49`). Both inherit `t : recAll testCfg z ct ad key = true`. Both retain `Loc` in the implication, and `Plain` includes digest and call exceptions. `CompiledCircuits.Cfg.rec_chainP` in `lean/shared/recursive-ledger/RecursiveGate/RegistryTestEnd.lean:15–35` begins with `mixAll … = true` and retains `AllK`, `AllSK`, accepted-chain and local witness conditions. The similarly named absence-proof variant has another file. `PlainWords/ChainTest.lean:99` and `PlainWords/ChainMet.lean:20` take success of a compiled test as input. `SOUNDNESS.md:59–67,169–173,211` describes the test network, one-chain evidence and compiler trust.

### Other standalone and privacy claims

* **Sponge.** `SpongeIndiffResults.sponge_simulator` in `lean/quantum-proofs/sponge-quantum-indifferentiability/SpongeIndiffStatements.lean:14–17,35–45` quantifies a simulator before the finite workspace and normalized plan. It assumes positive capacity and a nonzero length cap. The result bounds distance and event probabilities with `delta κ r c s` for κ = 22, or κ = 12 at cost at least 1,024. Lines 62–72 show the capped FIPS correspondence and charge a construction query of length bound `k` cost `2 * k - 1`. `shake256_bound` at 135–136 is a numeric inequality. The approximate `2^(c/3)` scale concerns that ideal-permutation cost measure. There is no concrete Keccak security claim here.
* **Parallel oracle lemmas.** `lean/quantum-proofs/quantum-oracle-kit/KitStatements.lean:19–33,45–49,79–81,158–160,183–189` gives `KitResults.k1`, `k2`, `k3`, `k5` and `k4d`. Conditions include finite types, group structure, program depth and agreement, target bounds, legality, closure, coin probabilities, list size or a decomposition of bad events as appropriate. The separate models need not agree (`SOUNDNESS.md:156–161`).
* **Stateless signatures.** Under `lean/signing/plain-signature-floors/SignatureFloors/`, `PlainSigFloors.forger_level_calls : ForgerCostLevelCalls` (`CoinCallFloors.lean:15`), `polyQueries : PolyQueries` (`PolynomialQueries.lean:5`) and `binomial_floor_joint : BinomialFloorJoint` (`JointBinomialFloor.lean:11`) hide the quantifiers behind definitions. `JointCoinStatements.lean:65–73` and `PolynomialCostStatements.lean:45–52,65–72` require finite oracle spaces, a joint call bound, completeness at least 1/2 and the specified advantage bound. Polynomial costs, exponentially many signatures and messages and sufficiently large λ yield `v ≥ c λ² / (log₂ λ)²` for some positive c. `JointBinomialStatement.lean:7–17` imposes perfect completeness, deterministic verification, size and parameter inequalities, and a particular square-root form. `LevelInstances.lean:187,226,363` names instances and a matching-order tree. `README.md:51` explicitly excludes practical-size conclusions.
* **One-step hiding.** `NodeHiding.HidingResults.wi_node` and `unlink_node` in `lean/zero-knowledge/proof-cycle-node-hiding/NodeHiding/NodeBounds.lean:10–23,29–49` require setup, `Nat.card Z = 2 ^ 256` and `N.ZSC S`. `StepInputs.input_wi` and `input_unlink` in `circuit-files/CircuitFiles/Games.lean:24,36–37,61,81–93` include `F.ok = true`, root and cardinality assumptions. The release bound includes two additional event probabilities. `SOUNDNESS.md:63–67` distinguishes true randomness from expanding a seed. The circuit layout claims in `CircuitFiles/Layout.lean:41,54,90` `built_sized`, `layout_fits` and `claims_fit` are indexed under `StepInputs` in the appendix.
* **Ledger privacy.** The two versions of `PrivacyGame.Logged.counted` and `PrivacyGame.Recursive.counted` have separate models under `lean/zero-knowledge/privacy-game-proofs/`. See `in-band/InBandCounted/LoggedCounters.lean:322–326`, `RecursiveCounters.lean:413–418`, `opaque/Counted/LoggedCounters.lean:273–277` and `RecursiveCounters.lean:337–342`. Positive sizes and restricted plays enter via `Makes` plus model-specific constraints. `PrivacyGame.Logged.floor_needed` and `PrivacyGame.Recursive.Run.ground_needed` (`opaque/Counted/SureWins.lean:33` and `GroundNeeded.lean:50`) delimit the game. `SOUNDNESS.md:89,198` explicitly leaves full wallet privacy open.

## 4. Assumptions and trust disclosed by the authors

`SOUNDNESS.md:16–28` distinguishes kernel proof, proof with compiled checks or bounded execution, exhaustive program checks, testing and paper arguments. Its A1–A8 and T1–T7 lists are explicit. I found no basis to label these assumptions concealed. Whether a particular application satisfies them requires separate evidence.

| Clause | Assumption and effect |
|---|---|
| A1, line 131 | Uniform random functions, permutations or ciphers as specified. Keyed BLAKE3 is idealized in many prototypes (`README.md:37`). The 128 kB single-step experiment also substitutes a uniform key. |
| A2, line 132 | Specified collision and fixed-target events have their assumed prices. The logged formalization admits them as bounds on particular finders. |
| A3, line 133 | Recursive witness extraction, including termination for the unranked lattice profile. No quantitative reduction here. Lines 194–195 explicitly call it close to the desired conclusion and reject single-level composition. |
| A4, line 134 | Constraints express the intended relations. Some results replace this with an acceptance test on inputs. |
| A5, line 135 | The named lattice assumptions include Module-SIS, Ring-SIS, SelfTargetMSIS and Module-LWE, with unlimited samples for diversified addresses. Binding is abstracted in the lattice ledger. |
| A6, line 136 | Signature unforgeability, secret-key hash pseudorandomness, AES permutation security and KEM security. |
| A7, line 137 | Empty start, sound transparent side, no repeated coins or mints, and trusted or fixed upgrades. |
| A8, line 138 | Correct devices and provers, specified leakage, uniform randomness and attentive users. |

**Trusted base.** Lines 144–150 cover the Lean kernel, Mathlib and checks (T1), statement and model fidelity (T2), standards and adapters (T3), compiled checkers and runtime (T4), loop limits (T5), prototype exports (T6) and measurement programs and estimators (T7). Lines 156–166 describe finite classical decision trees, finite quantum registers and unitary queries, separately defined games, incomplete links to external libraries, and vector testing. Lines 169–173 explain the distinction between proving a consequence of a checker returning true and establishing that it returns true on a particular file. Lines 175–189 describe fixed fuel and limits on completeness. The archived classification reports 2,230 counts, 31 well-founded recursions and 86 proved bounds. The local text count of 2,228 count patterns includes `Standards.Fips205.wots_*` at `lean/basis.txt:963`. Patterns can cover multiple names (`../../tools/lean/check.py:36–41`). I did not reconstruct that classification from all compiled definitions.

**Coverage of the remaining README claims.** These are the claims outside the local theorem statements, including the size figures. I assign the evidence grade used in the note. I did not rerun the measurement suite, assess primitive hardness or reproduce the paper-only cryptanalysis.

| README lines | Claim | Evidence and limit |
|---|---|---|
| 5–17, 27–29 | Zcash privacy and Tachyon pruning, aggregation, additive balance, key shifts and folding motivate twelve experimental ledgers from empty chains. The note asserts a quantum limitation on public, unbounded additive commitments with short unique encodings. | Background, design sketches and a paper argument (`SOUNDNESS.md:34`, `README.md:96`). No end-to-end theorem for existing Zcash follows. |
| 21–23 | 594-byte lattice commitment, seven-term sums, 38 kB zero-sum proof. Shifted key plus signature 2.9 or 3.4 kB, at most two signatures. Diversified addresses and ciphertexts 1,584 bytes versus 1,568. | Sizes, operating limits and paper security claims (`SOUNDNESS.md:35–40,101–103`). Address privacy and IND-CCA are separate from correct decoding. |
| 27–37 | Hash proofs can check amounts and signatures internally, requiring approval before proof completion in the described workflow. Hash recursion and lattice folding each end in a hash proof. | Architecture. The note quotes Tachyon 6.2/17.7 kB and 145 MB aggregator traffic, reports 81/60 kB and 286/84 kB, and 29/15 kB with additional layers and heuristics. At decimal kB, 60,000 / 500 = 120 bytes per payment. The under-1-kB comparison separates delivery of about 2 kB. `SOUNDNESS.md:104–108` identifies the run files and the quoted baseline. |
| 41–45 | Recursive extraction is assumed for two designs. Only one interactive lattice fold has a paper extractor. The logged design adds about 0.6 kB per payment, limits depth to 16 and gives a classical model bound. Full quantum security and full privacy remain open. | `SOUNDNESS.md:59–93,118–125,193–201`. Fold circuit agreement is tested. The norm-27 enumeration concerns one ideal, with symmetry argued for 63 others (line 76). |
| 49–51 | Polynomial checks fall from 24 to 13 in one example, two proofs shrink 13% and 14%. Ideal-sponge scaling and asymptotic stateless signature lower bounds. | The percentages and sample counts are computed (`SOUNDNESS.md:108`, `notes/short-proofs/reed-solomon-polynomial-multipliers.md:39–55`). The mathematical statements are conditional as detailed above. |
| 57–60, 94–107 | Oracle toolkit, lifting, Gaussian bounds and validators from bytes. Only standard axioms, two additional kernels, tests of prototypes and large circuit files. | Sections 1–3 above and `SOUNDNESS.md:144–189`. The complete three-kernel result remains historical. The compiled-check tables at lines 257–302 identify additional test inputs, including the one-proof cover step that does not pass at line 276. |

## 5. Verified limits and simplification

1. **Safety without progress is possible.** [Refusal.lean](probes/Refusal.lean) lines 6–10 proves the following statement by importing the note’s actual definitions.

```lean
theorem safetyWithoutProgress (W : Validator) (a : Apart) (f : Few W) :
    ∃ V : Validator, Supply V ∧ ∀ c files coins log blocks, V.run c files coins log blocks = none
```

   `ByteValidator.PlantedCases.none_supply` uses a constantly false guard (`lean/systems/lean-supply-reduction/Validator/Planted/WeakSupplyValidators.lean:38–39,63–64`). The new theorem makes rejection of every input explicit. Its premises are retained. This does not show that `theV` rejects valid payments. The second validator has the analogous `none_logged` source theorem at `lean/systems/lean-validator-trust/Planted/GuardFamily.lean:17–22,95–97`. The authors disclose the limitation at `SOUNDNESS.md:199`. It is a counterexample to inferring progress from safety alone.

2. **A fraction need not recover every row entry.** [FractionBoundary.lean](probes/FractionBoundary.lean) lines 7–30 imports the actual `Frac` relation. Over `ZMod 5`, with `k = r = 1`, the same nonzero polynomial `D = X` and numerator zero satisfy `Frac` on all five points for two rows differing at zero. This disproves the stronger pointwise reading. The authors explicitly allow unconstrained entries at the roots (`notes/short-proofs/reed-solomon-polynomial-multipliers.md:28–37`). The formal claim survives.

3. **Proof reuse.** [Simplification.lean](probes/Simplification.lean) lines 5–21 reproves `TowerLevels.plain_power_bound_bad` under the original hypotheses. It uses `conclusion_can_fail` to avoid the second degree calculation in `lean/systems/trusting-proximity-bound/PowerBound.lean:49–66,70–85`. In the original file this would require moving the helper earlier. The saving is modest. I found no verified dramatic shortcut to the headline theorems.

All three independent checks exited 0. Their exact outputs appear in [Refusal.log](probes/Refusal.log), [FractionBoundary.log](probes/FractionBoundary.log) and [Simplification.log](probes/Simplification.log).

```text
'Audit.safetyWithoutProgress' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.differentRows' depends on axioms: [propext, Classical.choice, Quot.sound]
[0, 0, 0, 0, 0]
'Audit.shorter_bad' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## 6. Source and axiom audit

The complete inventory has 1,431,471 lines, 9,593 files under `lean/` and 66 under `code/`. The source planner (`lean/build.py:25–62`) found 281 build units, no strays, no missing local module resolutions, 59 files from the standards note, and 11,755 module keys after import variants. The lock contains 1,023 lines. I matched each explicit claim’s unit and name to a lock label. I did not recompute the compiled statement hashes. The four witness wildcards at `lean/claims.txt:369,430,504,526` mean all public theorems of the named module (`../../tools/lean/README.md:56`). The remaining 251 witness entries are individually indexed.

| Static check after masking comments and strings | Result |
|---|---|
| `sorry`, `sorryAx` use, `axiom` declarations, `native_decide`, `bv_decide` | Zero detected. A raw `sorryAx` mention at `lean/systems/recursive-design-theorem/CodeWalks/CodeWalk.lean:19` names the constant for inspection. The two raw `axiom` strings are at `lean/systems/lean-validator-trust/CodeScan/CodeScan.lean:32,74`. |
| `admit` | 48 code tokens, reviewed as names or constructors including `lean/quantum-proofs/quantum-layer-ledger-bounds/NoDoubleSpend.lean:89,231,543` and `lean/shared/recursive-ledger/LedgerRules/Admissibility.lean:17,91–92`. No proof admission identified. |
| `#print axioms` | 13,434 commands in 4,107 files. Presence in source alone gives no result. |
| `partial`, `unsafe`, `opaque`, `implemented_by`, `extern` | 97, 77, 7, 9 and 4 tokens respectively. Every hit has a source line in [tokens.tsv](tokens.tsv). The imports of the 410 claim modules collectively include 35 `partial` tokens, including metaprogramming such as `lean/zero-knowledge/privacy-game-proofs/opaque/Counters/CleanRuns.lean:107`. Importing a file does not imply a theorem depends on all its declarations. |
| Opaque declarations | `code/keys/hash-key-blinding/circuits/RowTerms.lean:7`, `code/shared/device-shell/lean/Agree.lean:6`, `code/shared/lean-native/Oracle.lean:6–7`, `code/systems/proof-tower-machine-checks/Advice/Common.lean:16`, `lean/shared/recursive-ledger/LedgerRules/GameSearch.lean:9`, `lean/systems/recursive-machine-checks/tools/ToProg.lean:26`. None occurred in the local source files reachable via the named claim imports. These are separate from the seven library opaque entries in `lean/basis.txt:3–6`. |
| Model occupancy | `lean/basis.txt:95–115` explicitly lists 22 exceptions to the automatic construction search with explanations. They do not demonstrate 22 empty types. `SOUNDNESS.md:200,203–216` describes toy, missing and compiled instances. |
| Local probes | 53 of 54 declarations depended on `propext, Classical.choice, Quot.sound`. `LatticeNode.wrap246` needed just `propext, Quot.sound`. No extra axioms appeared in the probes. |

The static matching uses the note’s build plan and a source lexer. It does not expand all macros, resolve every implicit argument or prove that every definition faithfully formalizes the prose. The exact local probe types take precedence over contextual binder excerpts. The unresolved assurance question is a clean, attributable full replay and dependency audit of this revision. No proof or prototype in the source tree was modified.

