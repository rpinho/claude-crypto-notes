# Lean 4 claim-vs-proven audit · Threshold MPC-in-the-head

**Verdict.** The main formal result is a conditional, classical reduction. Lean checks the passage from an ideal preprocessing box with callers to a single signer, then to key-only forgery with explicit error and advantage terms. The final ideal-cipher compositions cover **two fast MQOM configurations and four SDitH configurations**. The ten-set claim concerns the component results. The real MPC step, hardness of key-only forgery and runtime estimates remain outside that proof. The note clearly distinguishes them at `README.md:129–133` and `SOUNDNESS.md:75–85,148–158`.

**Local findings.** I verified a minor boundary error in the strict inequality at `README.md:65`. It does not invalidate the Lean theorem. I found no concrete contradiction in the checked theorem statements. The separate Rust refinement project could not be rebuilt locally because Aeneas was unavailable. Its statements below have source-level evidence only.

**Audit root** is `<repo>/notes/000008-threshold-mpc-in-the-head`. All note paths are relative to this exact directory. Throughout the discussion of Selection, `Spec/` and `Proof/` expand to `lean/Selection/Spec/` and `lean/Selection/Proof/`. Line numbers start at 1. Evidence links refer to files next to this report. The source note's own `results/` is identified explicitly when cited.

- [Theorem register](signatures.md) contains the exact fully qualified theorem names, source headers, proposition bodies including hypotheses, and line ranges. [Lean output](axioms.log) gives the elaborated types and transitive axioms. [Rust theorem register](ties-signatures.md) covers the separate project.
- [File inventory](inventory.tsv) gives per-file SHA-256, lengths, imports and lexical findings. The scan covered 324 files and 53,765 lines. All 324 copies matched the originals byte for byte. I inspected the main definitions and proofs directly and used automated checks across the full tree. I did not manually rederive every proof or independently review the external cryptographic specifications.

**Verification summary.** The main build and six additional Lean test sources passed. All 262 checked proofs used only subsets of the three standard axioms, and the lock check matched all 127 entries. The counts in the stored run differ slightly from this local run. See section 4.

## 1. Proven in the Lean model

### What the theorem actually quantifies over

`lean/Selection/Challenge.lean:39–192` defines propositions, and `lean/Selection/Solution.lean:4–114` supplies proofs. For example, `Solution.protocol_to_signer` has type `Challenge.protocol_to_signer`. Its first conjunct is `Selection.Protocol.Unforgeable`. The corresponding theorem is `Selection.Protocol.unforgeable`, not the capitalized definition. The proof at `Proof/Threshold/Main.lean:10–21` uses the random-function game bound and adds the PRF difference. The short final proof relies on the earlier simulation lemmas.

| Claim and source | What the checked statement establishes |
| --- | --- |
| Selection signatures, `README.md:5–7,16–29,35–38` and `SOUNDNESS.md:29–36` | `Spec/Scheme.lean:14–17,24–60,77–110` requires an extractable link input via `place_link` and deterministic selection. The opening is a matrix action over the field and selection may return `none`. Key generation and preprocessing have no last-hash interface. The verifier has its own query type. Each scheme uses four 128-bit elements for the hidden value. MQOM has two preceding hashes and SDitH has zero. See `Spec/Mqom/Scheme.lean:10–23` and `Spec/Sdith/Scheme.lean:9–22`. The split and two rounds are definitions. `Spec/Protocol.lean:21–45,66–74` and `Spec/Threshold.lean:124–152` model sharing, quorum tests, masked answers and the MAC check. |
| Correct distribution, `SOUNDNESS.md:46` | `Selection.Protocol.Sanity.sameDistribution` at `Proof/Threshold/Checks.lean:8` proves `Spec/ThresholdSanity.lean:52–54` for valid protocols, positive threshold and a fitting plan. Both rounds use the same message. Signers and responding lists must satisfy the membership, distinctness and cardinality tests at lines 17–27. This is a distributional identity for the specified coordinator, with no liveness guarantee. |
| Theorem 2(a), `README.md:57–59` and `SOUNDNESS.md:44` | For fixed functions and PRF, fewer than `t` static corrupt holders, valid field/points/digests and an all-path round-two bound, the game win probability is at most the reduction's pre-game probability plus digest collision probability, the signed PRF advantage and `q₂ / 2^λ`. See `Spec/ThresholdStatement.lean:15–24`, `Spec/Threshold.lean:41–65` and `Spec/ThresholdReduction.lean:128–146`. |
| Call accounting, `SOUNDNESS.md:44,116–122` | `Spec/ThresholdStatement.lean:48–72,86–108` separates five counts. `ReductionCalls` requires `Bounded` and `Costs.Hold`. `ReductionHashCalls` charges up to `q.fn + (d+c)(q.presign+q.sign)`. `SingleUseInOnePass` equates Boolean results on the filtered list. It proves no asymptotic runtime. |
| Three rules, `README.md:40–42` and `SOUNDNESS.md:47` | `Selection.Protocol.rulesGiveSingleUse` at `Proof/Threshold/Callers.lean:131` proves zero probability of failure and an equality of win probabilities behind the callers. The log, fixed quorum and `2·size ≥ signers+t` cases are `Spec/Callers.lean:8–43`. `Duty.early` allows recording on approval or on answer. The modeled step is atomic. |
| Proposition 4, `SOUNDNESS.md:48` | `Selection.Protocol.keyCheckSound` at `Proof/Threshold/Key.lean:190` compares arbitrary Boolean-valued program tests on two outcome distributions. The loss is `degree·q / 2^λ` with odd degree at least `r+2` and a pathwise check budget. The modeled box, leakage and key generation are at `Spec/KeyCheck.lean:66–96`. `Spec/ThresholdSanity.lean:215–216` checks degrees 5 and 7 for keys of 2 and 5 elements. |
| Theorem 2(b), `README.md:59–65` and `SOUNDNESS.md:45` | `Selection.Single.preFromKeyOnly` requires equal owner and ordinary preprocessing. `Selection.Single.preFromKeyOnlyKinds` removes that equality using the adaptive `advAsk` term for a common simulator. See `Proof/Single/Main.lean:45–81` and `Spec/Owner.lean:31–42`. Both require conditional unpredictability and hash/presignature budgets. `Spec/Single.lean:72–109` gives the exact guessing term, separate resource bounds and level-1 rounding. |
| Lemma 13, `SOUNDNESS.md:61` | `Spec/Digest.lean:51–71` assumes `IgnoresString` for the raw verifier and `Strings` for the supplied program. The extra term is `(q+1)q/(2·2^n)`. The wrapper supplies the message on last-hash calls. The message digest is a fresh oracle. The extension allowing the string forger to query it is on paper. |
| Composition, `SOUNDNESS.md:62,78–83` | `Spec/Composition.lean:10–27,35–51,61–64` combines the callers, box, and ROM reduction. `Selection.Protocol.deployedROM` at `Proof/Compose/Main.lean:62` retains the key-only, simulator, guessing, collision, PRF, round-two and key-check terms. |

**What counts as a win matters.** `Spec/Threshold.lean:156–183` defines a complete request using every honest quorum member's round-one vote. A message with such a request is excluded from fresh forgeries even if round two never finishes. The owner's `.sign` branch at lines 120–126 records every queried message, without testing whether the returned value is a successful signature. For example, `Spec/Mqom/Scheme.lean:16,29–33` and `Spec/Mqom/Signer.lean:97–101` allow `none`. Thus “signed” at `README.md:57` should be read as queried for the owner. This is a game convention. I did not establish a difference in advantage.

**Single use is at the digest level.** At `Spec/Threshold.lean:160–161` the conclusion is `u.digest = v.digest`. The base game conjoins this predicate with forgery. `Spec/Composition.lean:20–22` instead measures forgery directly behind the modeled callers. The move to a statement about distinct messages uses the collision term for either digest at `Spec/Threshold.lean:61–65`. The paper explicitly uses a common digest at `tex/sec-class.tex:72`. The stronger operational wording at `README.md:40` must be read with A5 and A7.

### Scheme claims and numerical scope

| Claim and source | Verification and limits |
| --- | --- |
| Parameter sets, syntax, constraints and selection, `README.md:16–29,139` and `SOUNDNESS.md:51–52,139–143` | `Spec/Parameters.lean:10–18` pins the level-1 parameters. `Spec/Sdith/Statements.lean:14–30` covers generated keys, 56 accepted words by the `2^26`-block limit for a valid permutation, vanishing constraints, degree and invertibility. There are three correlated and three one-tree MQOM sets, plus four SDitH sets. Matching external formats requires additional evidence. |
| Correct signing and search | `Spec/Mqom/Statements.lean:51–56`, `Spec/MqomOne/Statements.lean:18–23` and `Spec/Sdith/Statements.lean:34–39` prove that selection fails or verification succeeds with probability one for all fixed functions. Failure of selection satisfies that disjunction. The separate `Signs` theorems use `RarelyFails` at `Spec/Search.lean:10–20`, with failure at most `2^-1000`, even allowing a row chosen from the other functions. See `Spec/Mqom/Meaning.lean:63–69`, `Spec/MqomOne/Share.lean:8–18` and `Spec/Sdith/Share.lean:8–21`. All average over an ideal cipher. The latter two sample random indices. |
| What verifiers establish, `SOUNDNESS.md:171–174` | `Spec/Mqom/Meaning.lean:57–60` and `Spec/MqomOne/Meaning.lean:43–46` prove refusal properties. `Spec/Sdith/Meaning.lean:36–43` lists constraints, path padding, recomputation and a final-hash test implied by acceptance. These statements do not imply verifier soundness or key-only security. |
| Tables and two openings, `README.md:40,46` and `SOUNDNESS.md:53–54` | `Spec/Mqom/Signer.lean:29` gives `1 + 17·8 = 137` entries for fast correlated trees. `Spec/Mqom/Statements.lean:33–47` proves the inverse relations and `TwoOpenings` under the common-root and differing-index hypotheses. The conclusion concerns the first 128-bit block alone. The broader recovery claim is marked as tested. `Spec/MqomOne/Compact.lean:129–147` gives 153, 144 and 140 entries. `Spec/Sdith/Compact.lean:96–115` gives 286, 270, 262 and 262 slots. The one-tree developments relate releases and prove equality of signature laws. |
| Lemma 6 and Proposition 7, `README.md:22–27` and `SOUNDNESS.md:55` | The `RecOfSigner` and `StreamsBijective` statements start at `Spec/Mqom/Statements.lean:86,97`, `Spec/MqomOne/Statements.lean:53,64` and `Spec/Sdith/Statements.lean:65,77`. They have key-pair and execution conditions. The inverse is an existence/uniqueness result (`tex/sec-lean.tex:13`). `MinEntropy` bounds **simulated** conditional mass by `2^-256` for MQOM and `2^-384` for SDitH, including compact variants. See the same files at lines 69–72, 36–39 and 52–55 and `Spec/PreGame.lean:74–78`. Tightness is existential in the other functions. There is no division by a zero-probability event. |
| Theorem 8 and its arithmetic, `README.md:79,140` and `SOUNDNESS.md:56–57` | `Spec/Seeds/Prf.lean:62–71,104–126` requires the two distributional identities of `Fits` on supported keys and the depth, size and distinctness conditions of `Shape`. Upper bounds `a,b` on the specified multi-key advantages give `D·a+b`. The one-key hybrid sums advantages. See `Spec/Sdith/Statements.lean:86–90`, `Spec/Sdith/Compact.lean:115–121` and `Spec/Sdith/Meaning.lean:102–115`. The last proves the plain one-key number below one at `2^50` sessions and `2^64` calls. Larger crossover estimates are reported computations. |
| Lemma 9 and Theorem 10, `SOUNDNESS.md:58–59` | `Spec/Hidden.lean:38–68,91–96` requires real and ideal laws, consistency, uniqueness and a mass inequality. It bounds both signs of the average difference by a clash probability. `Spec/Seeds/Ideal.lean:53–59` adds encryption, spread, separation and positive multiplicity assumptions. `Spec/Seeds/Hashed.lean:77–86` also needs distinct names, a commitment oracle, restrictions on calls and a distinguisher budget. These are conditional generic results. The scheme-specific proofs discharge the applicable structural conditions. |
| Theorem 12 and Lemma 11, `README.md:69–77` and `SOUNDNESS.md:60–61` | `Spec/Mqom/Ideal.lean:126–150` gives a two-sided simulation estimate and a one-sided fast corollary. `Spec/Mqom/Seeded.lean:21–28` covers the alternative owner. `Spec/MqomOne/Ideal.lean:12–27` and `Spec/MqomOne/Compact.lean:159–169` handle one tree. `Spec/MqomOne/Levels.lean:7–15` records counts for six configurations. `Spec/Mqom/Uniform.lean:137–151,153–163` compares generated and uniform games after a correction for key agreement and a factor `1−δ`. The bound `2^-119` uses random equation keys. It supplies no computational hardness theorem. |
| Whole ideal-box games, `README.md:131` and `SOUNDNESS.md:62,83` | `Selection.Mqom.deployedIdeal` at `Proof/Mqom/Deployed.lean:78–93`, `Selection.MqomOne.deployedIdeal` at `Proof/MqomOne/Deployed.lean:101–115` and `Selection.Sdith.deployedIdeal` at `Proof/Sdith/Deployed.lean:128–136` all retain key-only forgery, digest collision and a PRF difference. The correlated case also retains PGOW. The exact propositions appear in the appendix. |

#### Reconciling the constants

- **MQOM correlated.** `Spec/Mqom/Ideal.lean:147–150` has `advPgow + 4q′/2^128 + qp/2^111` and a guess budget `8(q′+26078qp)`. Expressing the PGOW term as the plain-guess benchmark plus an excess gives coefficient `4+8=12`. The session coefficient fits because `8·26078 + 2^17 = 339696 ≤ 2^19`, giving the looser `qp/2^109` of `README.md:74,77`. This is a change of accounting. The Lean result leaves the actual PGOW advantage in place. `Spec/Mqom/Whole.lean:10–18` adds the ROM guessing term. The deployed version counts owner encodings and uses 8 in place of 4 for the seeded owner.
- **MQOM one tree.** The compact fast estimate is `8q′/2^128 + qp/2^110` without PGOW (`README.md:73`). The pre-game call offsets in `Spec/MqomOne/Compact.lean:163–169` differ from those of the full game. The latter adds `61033·q.sign`. Both MQOM budgets count the designated cipher-key class. See `Spec/MqomOne/Ideal.lean:24–27` and `tex/sec-lean.tex:30–32`.
- **SDitH.** `Spec/Sdith/Statements.lean:105–124` bounds the mean difference by `9q′/2^128 + qp/2^level` for levels 109 and 106. `q′` includes key-generation work. Cipher grinding needs a mean `selCalls ≤ 2^14`, discharged for random indices by `Spec/Sdith/Share.lean:12`. The compact bound is `Spec/Sdith/Compact.lean:123–131`. `Spec/Sdith/Deployed.lean:33–51,81–84` bounds only the explicit numerical terms below 1 when the listed counts are at most `2^123` and total sessions at most `2^64`. The remaining advantages are still present.
- **Charging sessions.** `qp = q.presign + q.sign` includes unfinished sessions and owner calls. In the generic ROM composition the input hash budget is increased by `(d+c)qp` before the additional `qp` in `guessTerm`. This explains `q.fn+4qp` for MQOM and `q.fn+2qp` for SDitH. The concrete boxes charge `(5·checks+q.round2)/2^128` or `(7·checks+q.round2)/2^128`. These differ in scope from the paper's MPC costs.

### Checks against vacuity

`Selection.Protocol.Sanity.instanceHolds` at `Proof/Threshold/Checks.lean:54–64` discharges `Spec/ThresholdSanity.lean:209–213` for 128-bit fields, deterministic digests, `n < 2^128` and `corrupt.length+1=t`, and gives a specific 2-of-3 plan. The generic `Valid` structure itself does not require `t ≤ n`. That explains why a security inequality alone says little about whether one can sign. The distribution theorem separately requires a fitting plan.

The correlated and SDitH coordinator witnesses at `Spec/Mqom/Deployed.lean:29–41` and `Spec/Sdith/Deployed.lean:65–74` exhibit nontrivial permission and call budgets for 2-of-3. The SDitH witness includes three full `2^33` charges where applicable. The toy theorem in `Spec/ThresholdToy.lean:23–30` additionally restricts message lengths, oracle access and sessions. [ToyNumbers.lean](ToyNumbers.lean) checks its numerical expression below 1 for `h=128`, ten hash calls, three calls per round and one presignature. It also checks that with `2^128` hash calls that expression exceeds 1. Read `SOUNDNESS.md:165–167` as evidence of useful instances. The formula has no universal below-one guarantee for arbitrary budgets. This arithmetic says nothing about an actual success probability exceeding one.

## 2. Assumptions, trust and disclosure

**Disclosure assessment.** `SOUNDNESS.md:91–102` lists A1–A8 explicitly. None is a new axiom of the main library. Some are encoded in the interface or probability law. Others are needed to interpret the residual terms as small. The following crosswalk distinguishes them.

| Assumption | Where it enters and what is still required |
| --- | --- |
| A1 · key-only forgery, line 95 | `Spec/PreGame.lean:49–53` tests the returned pair directly. The reduction leaves that probability on the right. The MQOM argument imports specification Theorem 5.1 on paper. SDitH hardness is assumed. Explicit limitation at lines 151 and 174. |
| A2 · classical ROM, line 96 | `Spec/Scheme.lean:131–149` lazily caches independent outputs for indexed intermediate hashes and the final hash on structured arguments. Other functions remain fixed unless separately averaged. The actual encoding and domain separation need external justification (line 154). |
| A3 · ideal cipher or PRF, line 97 | `Spec/Cipher.lean:79–91` gives support and equal mass on valid permutation families. ICM results average over the family, with extra random indices or a hashed-commitment oracle where specified. A concrete AES circuit is outside that identification (lines 40,83). The SDitH salted-block PRF alternative is a separate conditional reduction. |
| A4 · correlated-tree PGOW, line 98 | The generated-key advantage and explicit guess count remain. Neither a time bound on an attacker nor a hardness estimate is verified. The paper's time qualification matters. The witnesses concerning this distinction are indexed at lines 169–170. |
| A5 · PRF, digests and secret keys, line 99 | `Spec/Threshold.lean:18–65` uses independent uniform keys by name and a comparison with independent random functions. The distinguishing advantage is a signed difference. Digest security is a collision event. Composed theorems fix the PRF independently and restrict counted digest calls (line 153). |
| A6 · MPC, line 100 | The majority committee of size at least `2t−1`, authenticated private channels, fresh streams and AES-CTR appear in the cited real-to-ideal step. The box starts with a dealer. `Spec/KeyCheck.lean:90–96` performs no distributed MPC execution. Lines 77 and 150 explicitly exclude this step from the local theorem. |
| A7 · durable single use, line 101 | `Spec/Callers.lean:16–40` and `Spec/Composition.lean:10–22` assume one rule per session with persistent records and an atomic state transition. They do not implement crash consistency, rollback resistance or a trusted external log. |
| A8 · parties and keys, line 102 | The corrupt list belongs to the protocol before play. The universal condition is `G.corrupt.length < G.t`. A single generated key and one owner interface, no session reinitialization under the same identifier, and no state corruption are built into `Spec/Threshold.lean:124–152,168–183`. There is no adaptive or multi-key theorem. |

**Probability and computational model.** The external source `../000006-faest/lean/Faest/Spec/Prob.lean:17–20,51–80` defines inductive oracle programs, simulation, pathwise budgets and rational expectations. `AtMost` quantifies over every reply and random branch, including refusals. The development uses finite random choices and terminating programs. It does not require all abstract keys, messages, replies or states to form one finite space. It does not model wall-clock time, quantum queries, strong unforgeability, resharing, faults, side channels or higher levels (`SOUNDNESS.md:116–158`).

**Trusted base.** T1–T5 at `SOUNDNESS.md:104–112` distinguish the Lean kernel, faithfulness of the definitions, efficiency of the algorithms, compilation for tests, and translation of Rust. The lock pins statements with their definitions. It cannot certify that the model agrees with a specification. The counter search, rejection sampling, tree depth and recovery, session limits and polynomial loops are catalogued at `SOUNDNESS.md:133–146` and `lean/basis.txt:5–14`. The source also discloses the dictionary/array cost interpretation, the possibly quadratic literal representations, the cipher enumeration and excluded calls (`SOUNDNESS.md:114–122`). The cross-library comparisons at lines 124–131 are claims about note 000222. They were outside this build.

### What stays on paper or relies on tests

| Claim | Evidence classification |
| --- | --- |
| Joint MQOM bound, `README.md:81–87` and `SOUNDNESS.md:63` | Paper and computation. The summed expression contains the MQ and excess PGOW terms, the linear `(14q′+3q)2^-128`, session and quadratic terms. The one-tree coefficient 10, stated call ranges and changes for an existing key are outside the Lean composition. `tex/sec-lean.tex:26–32` explicitly distinguishes these. |
| Corollary 5, `README.md:91–95,121` and `SOUNDNESS.md:48–50,77` | Paper argument over quoted Potluck results. This includes three-party 2-of-3, the stream factor and additive term, checks with coefficients 175 or 177, and larger-committee costs. The UC key check, extended openings, zero-share variant, program/listing validity and complete MPC composition remain on paper. The game version covers the listed (a), (b), (c), (e) variants. The paper and Lean differ on how SDitH key positions are sampled (line 150). |
| Related schemes and storage discussion, `README.md:18,29–31,95` and `SOUNDNESS.md:64–65,155` | Mirath and RYDE membership and applicability are argued. `Spec/Seeds/Hashed.lean:103–104` checks parameter arithmetic only. The exposed-input storage discussion and work estimates are argued/computed. `Spec/Toy.lean:177–188` covers a small oracle scheme. Its theorem is specific to that scheme. The quantum comparison is outside the classical proofs. |
| Conditions C1–C8 and implementation tests, `README.md:42,125–127,139–143` and `SOUNDNESS.md:66,69–72,85–89,168,171,176` | `tex/sec-conditions.tex:6–13` addresses encodings, local computation, session identity, storage, seeds/masks, approvals, presigning and key lifecycle. Bounded symbolic checks cover selected clauses of C1–C7. Reported evidence includes 90 of 103 changed symbolic models, 20 known answers, 40 Python threshold signatures accepted, Rust comparison over 4,096 keys, 14 transcripts with 35 planted changes, 3,677 Rust changes rejected and 146 survivors, and 1,586 of 1,622 Lean changes detected. A failed proof need not indicate a false proposition. The claimed eleven SDitH discrepancies and choice of reference-code behavior are external compatibility questions. |
| Timing and costs, `README.md:9,97–125` and `SOUNDNESS.md:72–73,156` | Computations and measurements. The note reports about 2 kB online per recipient and 137 delays/10.5 MB per party for default fast 2-of-3, plus LAN/WAN, storage, alternative settings, comparisons and abort limitations. The x86-64 taint claim has stated exceptions. Four of nine measured processors show differences. Timing, memory wiping, channel behavior and source-to-binary correspondence have no general Lean guarantee. |

### Rust refinement boundary

The [38 local declaration pairs](ties-signatures.md) are the 36 claims and two witnesses of `lean/ties/claims.txt:1–9`. The main file is `lean/ties/Refine/Mqom/Main.lean:26–150`. The following references use its sibling `Spec/` directory.

- `Statements.lean:16–18,69–88` restricts `Set` to fast and short. `Refine.Mqom.signs : Refine.Mqom.Signs` relates fixed coins and model execution to returned bytes or a panic if selection fails. `verifies` relates the verdict to parsing/model verification. `signaturesVerify` explicitly assumes successful key creation and signing. See also `lean/ties/README.md:3–10`.
- `Rounds.lean:100–131` gives a conditional state witness and requires successful record loading and matching `Holds`. Consent also uses the matching rule, quorum representation, digest and a conditional store-bind premise. Release filters empty openings. `Coordinator.lean:39–49` requires consistent key, presignature, ticket, shares and distinct respondents meeting the threshold.
- `SOUNDNESS.md:67–68,112` and `lean/ties/README.md:30–41` disclose the store abstraction, least-fixed-point loops, machine width, Charon/Aeneas, external function models, unmodeled wrappers, allocation, clearing and compiler boundaries. `lean/README.md:64–80` lists differences and omissions in transcript comparison. This source-level project cannot establish all deployed behavior.

## 3. Concrete discrepancies and proof simplification

**Minor wording issue, verified.** `README.md:65` says the last term is “below” the displayed estimate. `Spec/Single.lean:74,108–110` and `Proof/Single/Calls.lean:213–230` use `≤`. The natural-number hypotheses admit `q=qp=0`. The expression and the estimate are then both zero. [Endpoint.lean](Endpoint.lean) lines 7–20 proves the identity for any scheme, checks the numerical hypotheses and negated strict inequality for fast MQOM, and evaluates the pair. “At most” is accurate for all budgets. This is an endpoint of the numerical comparison only. It leaves the security theorem intact.

**No additional verified theorem failure.** I did not find evidence of an undisclosed axiom, vacuous main reduction or false Lean conclusion in the checked library. This conclusion is limited to the definitions and evidence audited here. The two-openings scope, conditional selection success, remaining hardness terms and ideal-box boundary are disclosed. The separate Rust build failure is a dependency limitation.

**Shorter proof.** [Short.lean](Short.lean) lines 5–8 proves exactly `Selection.Protocol.Sanity.BudgetsCount` from the specification alone. It replaces the separate key cases and manual existential equivalence at `Proof/Threshold/Count.lean:322–328` with one destructuring step and simplification. It uses only `propext` and `Quot.sound`. This is a local simplification. I did not verify a dramatic shortening of the core reductions. Their exported wrappers are already short.

## 4. Local execution and reproducibility

I copied `lean/` and the sibling Lean projects named at `lean/lakefile.toml:7–17` into `results/build/`. The working directory below is the copy. I added the note's documentation and referenced paths to the copy to let the names check inspect them. No build targeted the source note. The default target contains 254 Lean files. The other six main test sources typechecked via the three module targets and `Test/Names.lean`. The 64 files under `lean/ties/` received the source scan and refinement statement review. The two ties test helpers were not executed.

### Reproduction commands

Run in the audit output directory. These commands assume the retained copies. `src` is the read-only audit root above.

~~~sh
out="$PWD"
src=<repo>/notes/000008-threshold-mpc-in-the-head
cd "$out/build/000008-threshold-mpc-in-the-head/lean"
export XDG_CACHE_HOME="$out/cache" PYTHONDONTWRITEBYTECODE=1 JOBS=4 TMPDIR="$out/tmp" SCANS="$out/scan-cache"
lean --version
lake --version
lake build
lake build +MqomKat +SdithKat +Replay.Signing
lake env lean Test/Names.lean
lake env lean --run Test/Names.lean
python3 "$out/inventory.py" "$src"
python3 "$out/tools-lean/check.py" audit basis lock spec built used
lake env lean --run "$out/Index.lean" > "$out/declarations.tsv"
python3 "$out/register.py" "$src"
lake env lean "$out/Axioms.lean" > "$out/axioms.log" 2>&1
echo "exit=$?" >> "$out/axioms.log"
python3 "$out/validate.py"
lake env lean "$out/Core.lean"
lake env lean "$out/Endpoint.lean"
lake env lean "$out/Short.lean"
lake env lean "$out/ToyNumbers.lean"
(cd ties && lake build)
~~~

**Inspection method.** [Index.lean](Index.lean) reads the imported environment of `Selection.Solution`. [register.py](register.py) pairs every closed proposition of `Selection.Spec` and `Selection.Challenge` with the unique theorem having that named type. It extracts the exact source ranges and generates [Axioms.lean](Axioms.lean). [validate.py](validate.py) compares the names and types to Lean's output and checks the range bounds. The Rust list is parsed from `lean/ties/claims.txt` and matched against the headers and definition text. There is no inference of a Rust proof pass from these matches.

**Portability.** In a copy of the repository's external `tools/lean/note.py` I disabled only line 11, which attempted to raise the process stack to the hard limit and failed with `ValueError: current limit exceeds maximum limit`. [port.diff](port.diff) records that change. The scanner and proof sources were unchanged. The first names run lacked non-Lean paths in the isolated copy ([initial log](names.log)). Restoring those paths in the copy gave [a clean run](names-full.log). The check counts references, including paths and repeated names, at `lean/Test/Names.lean:51–56,71`.

### Selected command output

The following blocks are excerpts from [build.log](build.log), [tests-build.log](tests-build.log), [names-full.log](names-full.log), [audit.log](audit.log), [validation.log](validation.log) and [core.log](core.log).

~~~text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
✔ [289/290] Built Selection.Solution (291ms)
Build completed successfully (290 jobs).
~~~

~~~text
✔ [85/85] Built Replay.Signing (6.1s)
Build completed successfully (85 jobs).
exit=0
exit=0
~~~

~~~text
523 names resolved
exit=0
~~~

~~~text
PASS audit: 287 modules, 11404 theorems; listed: 1 statement opaque
PASS basis: listed: 66 statement count, 2 statement ends, 9 statement shown
PASS lock: 127 statements, 4623 lines of definitions under them
PASS spec: 80 modules; listed: 17 module instance, 6 module unreached, 5 statement search
PASS built: 84 types; listed: 1 statement unbuilt
PASS used: listed: 504 module unused
exit=0
~~~

~~~text
Matched #check and #print axioms against declaration index: 262
Solution bundles: 33
Component propositions: 144
Witness propositions: 85
240 propext, Classical.choice, Quot.sound
18 propext, Quot.sound
4 propext
Unexpected dependencies: 0
ties-signatures.md range checks passed
signatures.md range checks passed
~~~

~~~text
'Selection.Protocol.unforgeable' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Protocol.rulesGiveSingleUse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Protocol.keyCheckSound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Single.preFromKeyOnly' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Single.preFromKeyOnlyKinds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Protocol.deployedROM' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Mqom.deployedIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.MqomOne.deployedIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Sdith.deployedIdeal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Sdith.deployedLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Selection.Protocol.toyThreshold' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
~~~

**Trust markers.** [inventory.py](inventory.py) read the full contents of each Lean file and classified raw token hits against a comment/string mask. [inventory.log](inventory.log) and [lexical.log](lexical.log) record 432 `decide +kernel` occurrences in Selection and 15 in ties. The two string hits at `lean/Test/Names.lean:14` are entries in an allowlist of prose terms. The only flagged code tokens were `unsafe def main` at `lean/Test/Names.lean:27` and `partial def reach` at `lean/ties/test/Reach.lean:8`. Neither is a proof declaration. No source command `#print axioms` or code token `sorry`, `sorryAx`, `admit`, `axiom`, `opaque` or `native_decide` was found. The audit harness supplied the axiom queries. The semantic scan found one listed opaque under statements, `String.Internal.append` (`lean/basis.txt:3`). The ties allowlist also names `System.Platform.getNumBits` (`lean/ties/basis.txt:3–4`). The main scanner's listed search and unused/unbuilt cases have explanations at `lean/basis.txt:52–59`. In particular `Sdith.Indices` is listed as constructed via admissibility, a case the automatic constructor check misses.

**Provenance of counts.** The note's stored `results/check-full.txt:59–72` reports 11,414 theorems and 522 names. I observed 11,404 and 523, with 287 scanned modules and a matching lock for all 127 entries. I did not establish a cause for the count differences. The large theorem count includes supporting declarations in the loaded modules. The 262 pairs are the 33 bundles plus 144 component propositions and 85 witnesses. These counts answer different questions.

**Executable audit checks.** Output from [endpoint.log](endpoint.log), [short.log](short.log) and [toy-numbers.log](toy-numbers.log) follows.

~~~text
'Audit.zeroExample' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.zeroEndpoint' depends on axioms: [propext, Classical.choice, Quot.sound]
(0, 0)
exit=0
~~~

~~~text
'Audit.budgetsShort' depends on axioms: [propext, Quot.sound]
exit=0
~~~

~~~text
'Audit.sampleSmall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.sampleLarge' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
~~~

**Blocked Rust build.** `lean/ties/lake-manifest.json:32–40` requires the local Aeneas library. `check.sh:87–91` normally prepares it. The repository had no such library or matching archive available in the searched audit tree. A read-only attempt to reach the upstream repository failed. The [build log](ties-build.log) and [dependency log](aeneas.log) read as follows.

~~~text
error: aeneas: package directory not found: <audit_root>/megaswarm_wave2_applied/000008-threshold-mpc-in-the-head/results/build/000008-threshold-mpc-in-the-head/lean/ties/../../../../tools/aeneas/library
exit=1
~~~

~~~text
fatal: unable to access 'https://github.com/AeneasVerif/aeneas/': Could not resolve host: github.com
exit=128
~~~

The note's own `results/check-full.txt:73–94` records successful known-answer, transcript, replay, alternate-kernel and ties stages. Its 40 ties lock entries include two Faest lemmas (`lean/ties/claims.lock:1–2`). I did not reproduce these stages, translation, the full mutation campaign, performance measurements or external reference acceptance. `lake build` typechecked the proof modules and the additional test targets compiled the harnesses. It did not run the test vectors. No part of the local result relies on treating the recorded run as my own.

## Appendix · Exact theorem signatures and principal hypotheses

The 33 bundle declarations below are in namespace `Solution`. They are followed by the exact central proposition definitions and relevant premises. The [full register](signatures.md) gives all 262 theorem headers, the expanded bundle definitions and the corresponding specification bodies. [Rust declarations](ties-signatures.md) gives the equivalent source list for the separate project.

### Exported bundles

`lean/Selection/Solution.lean:7–112`

~~~lean
theorem protocol_to_signer : Challenge.protocol_to_signer
theorem signer_to_key_only : Challenge.signer_to_key_only
theorem two_algorithms : Challenge.two_algorithms
theorem protocol_correct : Challenge.protocol_correct
theorem single_use : Challenge.single_use
theorem key_check : Challenge.key_check
theorem digests : Challenge.digests
theorem birthday : Challenge.birthday
theorem compositions : Challenge.compositions
theorem hidden_calls : Challenge.hidden_calls
theorem trees_from_prf : Challenge.trees_from_prf
theorem trees_ideal : Challenge.trees_ideal
theorem trees_hashed : Challenge.trees_hashed
theorem sampling : Challenge.sampling
theorem schemes_correct : Challenge.schemes_correct
theorem schemes_sign : Challenge.schemes_sign
theorem recomputation : Challenge.recomputation
theorem min_entropy : Challenge.min_entropy
theorem tables_correlated : Challenge.tables_correlated
theorem tables_one_tree : Challenge.tables_one_tree
theorem verifiers : Challenge.verifiers
theorem mqom_correlated : Challenge.mqom_correlated
theorem mqom_one_tree : Challenge.mqom_one_tree
theorem mqom_instances : Challenge.mqom_instances
theorem mqom_signer : Challenge.mqom_signer
theorem mqom_deployed : Challenge.mqom_deployed
theorem mqom_search : Challenge.mqom_search
theorem sdith_form : Challenge.sdith_form
theorem sdith_from_prf : Challenge.sdith_from_prf
theorem sdith_ideal : Challenge.sdith_ideal
theorem sdith_search : Challenge.sdith_search
theorem sdith_signer : Challenge.sdith_signer
theorem sdith_deployed : Challenge.sdith_deployed
~~~

### Selected exact types and definitions

`lean/Selection/Spec/Protocol.lean:39–45`

~~~lean
structure Valid : Prop where
  pos : 0 < G.S.lam
  field : ∀ a b : G.S.K, a * b = 0 → a = 0 ∨ b = 0
  distinct : ∀ i j, G.point i = G.point j → i = j
  nonzero : ∀ i, G.point i ≠ 0
  mu_det : ∀ msg, Deterministic (G.mu msg)
  digest_det : ∀ pk msg, Deterministic (G.digest pk msg)
~~~

`lean/Selection/Spec/ThresholdStatement.lean:15–20`

~~~lean
def ForAll (P : Protocol → Prop) : Prop := ∀ G : Protocol, G.Valid → G.corrupt.length < G.t → P G

/-- The three advantages in part (a) of `thm:main`. -/
def advantages (G : Protocol) (F : G.S.Functions) (f : Prf G) (A : G.Forger) : Rat :=
  G.S.probWith F (G.S.preGame (G.reduction A)) + G.S.probWith F (G.crGame (G.collisionFinder A)) +
    G.advPrf F f (G.experiment A)
~~~

`lean/Selection/Spec/ThresholdStatement.lean:26`

~~~lean
def Box.Fits (B : Box) (G : Protocol) : Prop := B.degree % 2 = 1 ∧ G.S.r + 2 ≤ B.degree
~~~

#### `Selection.Protocol.unforgeable`

Component · `lean/Selection/Proof/Threshold/Main.lean:16–19` · `lean/Selection/Spec/ThresholdStatement.lean:23–24`

~~~lean
theorem unforgeable : Unforgeable

def Unforgeable : Prop := ForAll fun G => ∀ F f (A : G.Forger) (q₂ : Nat), (∀ pk, (A pk).AtMost Call.isRound2 q₂) →
  G.S.probWith F (G.game f A) ≤ G.advantages F f A + (q₂ : Rat) / 2 ^ G.S.lam
~~~

#### `Selection.Protocol.rulesGiveSingleUse`

Component · `lean/Selection/Proof/Threshold/Callers.lean:131–137` · `lean/Selection/Spec/ThresholdStatement.lean:41–44`

~~~lean
theorem rulesGiveSingleUse : RulesGiveSingleUse

def RulesGiveSingleUse : Prop := ForAll fun G => ∀ rule F f (A : G.Forger),
  let run := G.withPrf f (G.play (G.behind rule A))
  G.S.probWith F (do pure (!G.singleUse (← run).2.2.votes)) = 0 ∧
  G.S.probWith F (run >>= G.forged) = G.S.probWith F (G.game f (G.behind rule A))
~~~

#### `Selection.Protocol.keyCheckSound`

Component · `lean/Selection/Proof/Threshold/Key.lean:190–193` · `lean/Selection/Spec/ThresholdStatement.lean:30–33`

~~~lean
theorem keyCheckSound : KeyCheckSound

def KeyCheckSound : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ F f (A : G.BoxForger B) (q : Nat),
  (∀ pk sh, (A pk sh).AtMost BoxCall.isCheck q) → ∀ test : G.Outcome → Prog G.S.All Bool,
  G.S.probWith F (G.withPrf f (G.boxPlay B A) >>= test) ≤
    G.S.probWith F (G.withPrf f (G.play (G.ofBox B A)) >>= test) + ((B.degree * q : Nat) : Rat) / 2 ^ G.S.lam
~~~

`lean/Selection/Spec/PreGame.lean:74–78`

~~~lean
open Classical in
/-- Given `pub`, each value of `a` has probability at most `p`. -/
def Unpredictable (f : S.Others) (sim : S.Simulator) (p : Rat) : Prop := ∀ pk ch pub a,
  S.probOthers f (do let t ← sim pk ch; pure (decide (t.1 = pub ∧ t.2.1 = a))) ≤
    p * S.probOthers f (do let t ← sim pk ch; pure (decide (t.1 = pub)))
~~~

`lean/Selection/Spec/Single.lean:72–74`

~~~lean
def Bounded (A : S.PreForger) (q qp : Nat) : Prop := ∀ pk, (A pk).AtMost PreQ.isHash q ∧ (A pk).AtMost PreQ.isPre qp

def guessTerm (q qp : Nat) (p : Rat) : Rat := qp * (q + qp) * (p + S.d / 2 ^ S.γ)
~~~

#### `Selection.Single.preFromKeyOnly`

Component · `lean/Selection/Proof/Single/Main.lean:80–81` · `lean/Selection/Spec/Single.lean:84–88`

~~~lean
theorem preFromKeyOnly : PreFromKeyOnly

def PreFromKeyOnly : Prop :=
  ∀ (S : Scheme) (f : S.Others) (sim : S.Simulator) (p : Rat), S.preOwner = S.pre → S.Unpredictable f sim p →
  ∀ (A : S.PreForger) (q qp : Nat), S.Bounded A q qp →
    S.probROM f (S.preGame A) ≤
      S.probROM f (S.nmaGame (S.nmaForger sim A)) + S.advZk f sim qp (S.distinguisher sim A) + S.guessTerm q qp p
~~~

#### `Selection.Single.preFromKeyOnlyKinds`

Component · `lean/Selection/Proof/Single/Main.lean:45–64` · `lean/Selection/Spec/Owner.lean:31–35`

~~~lean
theorem preFromKeyOnlyKinds : PreFromKeyOnlyKinds

def PreFromKeyOnlyKinds : Prop :=
  ∀ (S : Scheme) (f : S.Others) (sim : S.Simulator) (p : Rat), S.Unpredictable f sim p →
  ∀ (A : S.PreForger) (q qp : Nat), S.Bounded A q qp →
    S.probROM f (S.preGame A) ≤
      S.probROM f (S.nmaGame (S.nmaForger sim A)) + S.advAsk f S.preBy sim qp (S.asker sim A) + S.guessTerm q qp p
~~~

#### `Selection.Single.guessTermLevel`

Component · `lean/Selection/Proof/Single/Calls.lean:213–230` · `lean/Selection/Spec/Single.lean:108–110`

~~~lean
theorem guessTermLevel : GuessTermLevel

def GuessTermLevel : Prop :=
  ∀ (S : Scheme) (q qp : Nat) (p : Rat), S.d ≤ 2 → 256 ≤ S.γ → p ≤ 1 / 2 ^ 256 → qp ≤ 2 ^ 64 →
    S.guessTerm q qp p ≤ (q + qp) / 2 ^ 190
~~~

`lean/Selection/Spec/Composition.lean:35–42`

~~~lean
def boundROM (o : G.S.Others) (f : Prf G) (sim : G.S.Simulator) (p : Rat) (A : G.Forger) (q : Budget) : Rat :=
  let qp := q.presign + q.sign
  G.S.probROM o (G.S.nmaGame (G.S.nmaForger sim (G.reduction A))) +
    G.S.advAsk o G.S.preBy sim qp (G.S.asker sim (G.reduction A)) +
    G.S.guessTerm (q.fn + (G.S.d + G.S.c) * qp) qp p +
    G.S.probROM o (G.crGame (G.collisionFinder A)) +
    (G.S.probROM o (G.withPrf f (G.experiment A)) - G.S.probROM o (G.withRandom (G.experiment A))) +
    (q.round2 : Rat) / 2 ^ G.S.lam
~~~

`lean/Selection/Spec/Composition.lean:48–51`

~~~lean
def BoxBounded {G : Protocol} {B : Box} (A : G.BoxForger B) (checks : Nat) (q : Budget) : Prop := ∀ pk sh,
  let atMost (p : Call G → Bool) := (A pk sh).AtMost (BoxCall.leadsTo p)
  (A pk sh).AtMost BoxCall.isCheck checks ∧ atMost (Call.isFn Scheme.Query.isHash) q.fn ∧ atMost Call.isSign q.sign ∧
    atMost Call.isPresign q.presign ∧ atMost Call.isRound1 q.round1 ∧ atMost Call.isRound2 q.round2
~~~

#### `Selection.Protocol.deployedROM`

Component · `lean/Selection/Proof/Compose/Main.lean:62–70` · `lean/Selection/Spec/Composition.lean:61–64`

~~~lean
theorem deployedROM : DeployedROM

def DeployedROM : Prop := ForAll fun G => ∀ B : Box, B.Fits G → ∀ rule o f sim p, G.S.Unpredictable o sim p →
  ∀ (A : G.BoxForger B) (checks : Nat) q, BoxBounded A checks q →
  G.S.probROM o (G.deployed B rule f A) ≤
    G.boundROM o f sim p (G.behind rule (G.ofBox B A)) q + ((B.degree * checks : Nat) : Rat) / 2 ^ G.S.lam
~~~

#### `Selection.Mqom.deployedIdeal`

Component · `lean/Selection/Proof/Mqom/Deployed.lean:78–93` · `lean/Selection/Spec/Mqom/Deployed.lean:10–27`

~~~lean
theorem _root_.Selection.Mqom.deployedIdeal : DeployedIdeal

def DeployedIdeal : Prop := ∀ seeded [DecidableEq (PK .fast)] n t point corrupt mu digest,
  let G : Protocol := ⟨withOwner .fast seeded, n, t, point, corrupt, 256, mu, digest⟩
  G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Call.counts 0) →
  (∀ pk msg, (digest pk msg).AtMost Call.counts 0) →
  ∀ rule (H : Hashes .fast) f (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
  (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Call.counts))) qc) →
  let qp := q.presign + q.sign
  let q' := qc + 4352 * q.sign + 2 * 4288 + 26078
  let A' := G.behind rule (G.ofBox _ A)
  let B := Mqom.reduction 4 qp (G.S.distinguisher sim (G.reduction A'))
  let pr (game : Prog G.S.All Bool) := icm fun E => G.S.probROM ((cipherIn H).fns E) game
  qp ≤ 2 ^ 64 →
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger sim (G.reduction A'))) + advPgow H B + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
    (if seeded then 8 else 4) * q' / 2 ^ 128 + qp / 2 ^ 111 + ((q.fn + 4 * qp : Nat) : Rat) / 2 ^ 190 +
    ((5 * checks + q.round2 : Nat) : Rat) / 2 ^ 128 ∧
  ∀ pk, (B pk).AtMost GuessQ.isGuess (8 * (q' + 26078 * qp))
~~~

#### `Selection.MqomOne.deployedIdeal`

Component · `lean/Selection/Proof/MqomOne/Deployed.lean:101–115` · `lean/Selection/Spec/MqomOne/Deployed.lean:8–23`

~~~lean
theorem _root_.Selection.MqomOne.deployedIdeal : MqomOne.DeployedIdeal

def DeployedIdeal : Prop := ∀ [DecidableEq (PK .fast)] n t point corrupt mu digest,
  let G : Protocol := ⟨compact .fast, n, t, point, corrupt, 256, mu, digest⟩
  G.Valid → corrupt.length < t → (∀ msg, (mu msg).AtMost Mqom.Call.counts 0) →
  (∀ pk msg, (digest pk msg).AtMost Mqom.Call.counts 0) →
  ∀ rule (H : Hashes .fast) f (A : G.BoxForger ⟨5, 128⟩) (checks qc : Nat) q, BoxBounded A checks q →
  (∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Mqom.Call.counts))) qc) →
  let qp := q.presign + q.sign
  let q' := qc + 61033 * q.sign + 2 * 4288 + 26111
  let A' := G.behind rule (G.ofBox _ A)
  let pr (game : Prog G.S.All Bool) := icm fun E => G.S.probROM ((cipherIn H).fns E) game
  qp ≤ 2 ^ 64 →
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger compactSim (G.reduction A'))) + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) +
    8 * q' / 2 ^ 128 + qp / 2 ^ 110 + ((q.fn + 4 * qp : Nat) : Rat) / 2 ^ 190 +
    ((5 * checks + q.round2 : Nat) : Rat) / 2 ^ 128
~~~

`lean/Selection/Spec/Sdith/Deployed.lean:39–51`

~~~lean
def Table.terms (T : Table P) (qc checks : Nat) (q : Protocol.Budget) : Rat :=
  let qp := q.presign + q.sign
  let q' := qc + T.encCalls * q.sign + P.verifyCalls + 39800
  9 * q' / 2 ^ 128 + qp / 2 ^ P.level + qp * (q.fn + 2 * qp) / 2 ^ 384 + (7 * checks + q.round2) / 2 ^ 128

/-- The digests do not call the cipher, and the forger calls it `qc` times. -/
def Meets (T : Table P) [DecidableEq PK] (n t point corrupt keyBits mu digest) :
    let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
    G.BoxForger ⟨7, 128⟩ → (qc checks : Nat) → Protocol.Budget → Prop := fun A qc checks q =>
  let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
  G.Valid ∧ corrupt.length < t ∧ (∀ msg, (mu msg).AtMost Call.isCipher 0) ∧ (∀ pk msg, (digest pk msg).AtMost Call.isCipher 0) ∧
  BoxBounded A checks q ∧ q.presign + q.sign ≤ 2 ^ 64 ∧
  ∀ pk sh, (A pk sh).AtMost (BoxCall.leadsTo (Call.isFn (Scheme.Query.otherIn Call.isCipher))) qc
~~~

#### `Selection.Sdith.deployedIdeal`

Component · `lean/Selection/Proof/Sdith/Deployed.lean:128–136` · `lean/Selection/Spec/Sdith/Deployed.lean:55–63`

~~~lean
theorem deployedIdeal : DeployedIdeal

def DeployedIdeal : Prop := ∀ P, ∀ T ∈ tables P, ∀ [DecidableEq PK] n t point corrupt keyBits mu digest,
  let G : Protocol := ⟨T.scheme, n, t, point, corrupt, keyBits, mu, digest⟩
  ∀ (A : G.BoxForger ⟨7, 128⟩) qc checks q, Meets T n t point corrupt keyBits mu digest A qc checks q →
  ∀ hashes : Prog Sig.empty (Hashes P), (P.cipher → hashes.expect selCalls ≤ 2 ^ 14) → ∀ rule f,
  let A' := G.behind rule (G.ofBox _ A)
  let pr (game : Prog G.S.All Bool) := mean hashes fun o => G.S.probROM o game
  pr (G.deployed _ rule f A) ≤
    pr (G.S.nmaGame (G.S.nmaForger T.sim (G.reduction A'))) + pr (G.crGame (G.collisionFinder A')) +
    (pr (G.withPrf f (G.experiment A')) - pr (G.withRandom (G.experiment A'))) + T.terms qc checks q
~~~

#### `Selection.Sdith.deployedLevel`

Component · `lean/Selection/Proof/Sdith/Deployed.lean:155–173` · `lean/Selection/Spec/Sdith/Deployed.lean:82–84`

~~~lean
theorem deployedLevel : DeployedLevel

def DeployedLevel : Prop := ∀ P, ∀ T ∈ tables P, ∀ (Q qc checks : Nat) (q : Protocol.Budget), q.presign + q.sign ≤ 2 ^ 64 →
  qc ≤ Q → checks ≤ Q → q.fn ≤ Q → q.round2 ≤ Q → Q ≤ 2 ^ 123 →
  T.terms qc checks q ≤ 17 * Q / 2 ^ 128 + (q.presign + q.sign + 1) / 2 ^ (P.level - 1) ∧ T.terms qc checks q < 1
~~~
