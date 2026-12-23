# Threshold ML-DSA — Lean proof compression and premise audit

**The revised proofs save 264 lines across two modules (7.41%). All 206 original theorem types matched exactly.** Lean 4.34.1 replayed the revised declarations in the kernel. The two modules and [witness file](VacuityCheck.lean) contain zero `sorry` terms. The only reported axioms were `propext`, `Classical.choice` and `Quot.sound`.

**The clearest scope finding concerns signing progress.** Lean checked a published ML-DSA-65 signing vector and derived acceptance from the note's correctness theorem. Setting only the number of attempts to zero preserves the same paired keys while making the success premises of all four signing implications false. The note explicitly documents this boundary in [the definition of Correct](build/local/Fips204/Statement/Claims.lean#L91).

## Proof changes and measurements

| Module | Original lines | Revised lines | Removed | Reduction | Original mean | Revised mean |
|---|---:|---:|---:|---:|---:|---:|
| [GyreHelped.Proof.Blame.SimBadH](compressed/GyreHelped/Proof/Blame/SimBadH.lean) | 1,789 | 1,648 | 141 | 7.881498% | 7.210202 s | 7.024069 s |
| [Freshet.Proof.Views.HideBad](compressed/Freshet/Proof/Views/HideBad.lean) | 1,772 | 1,649 | 123 | 6.941309% | 10.865924 s | 12.315483 s |
| **Combined** | **3,561** | **3,297** | **264** | **7.413648%** | **18.076126 s** | **19.339552 s** |

[Ranking](logs/ranking.tsv) covers theorem-bearing files in the main Lake project's default targets. The separate Rust translation and refinement tree, runners and check utilities are outside that ranking. `Freshet/Proof/Core/BadB.lean` ranked first at 2,065 lines. I selected ranks two and three because they contain repeated case analyses across two distinct proof families. The untouched [baseline copies](original/) were compared byte for byte with the note at repository revision `a9d52cd52f439085d5bcb306a8c318cd258878e9`. All writes stayed under the results directory.

- **SimBadH** shares the single-row drop argument in `closedSum`, handles requests for other batches once in `plan_ask`, and derives the properties of a fresh batch once in `slot_step`. [Patch](checks/SimBadH.patch) · [105 type comparisons and replay](logs/SimBadH.types.log) · [axioms](logs/SimBadH.axioms.log)
- **HideBad** uses one injectivity lemma, `markedFiber`, for three counting bounds. It handles the no-collision case by taking an empty set in the general bound and shares the call-count tactics across move cases. Explicit rewrites kept several large dependent proof terms smaller. [Patch](checks/HideBad.patch) · [101 type comparisons and replay](logs/HideBad.types.log) · [axioms](logs/HideBad.axioms.log)

[verify.py](verify.py) compares the original theorem headers through the proof delimiter, then compiles both variants under the same module name in separate source roots. [Compare.lean](Compare.lean) checks universe parameters and uses `Lean.Expr.equal` on the types in the two object files, including binder names and annotations. It replays every candidate declaration over the declared imports. The [generated checks](checks/) run `#print axioms` on the 206 named theorems and both new private helpers. The axiom check covers transitive dependencies. Verification covers the two selected modules and the witness file.

### Timing and compiled size

Each observation is a fresh Lean process writing an object file with the dependencies already built. Order was original, revised, revised, original for each module. Wall times include process startup, imports, elaboration, kernel checking and serialization. They exclude dependency builds, separate replay and axiom printing. Counts use newline bytes as in `wc -l`, including comments and blank lines. The combined reduction uses the original total as its denominator.

| Module | Original runs in ns | Revised runs in ns | Proof objects before | Proof objects after |
|---|---:|---:|---:|---:|
| [SimBadH](logs/SimBadH.json) | 6,546,755,000 / 7,873,649,000 | 6,834,102,542 / 7,214,035,791 | 196,687 | 193,106 |
| [HideBad](logs/HideBad.json) | 11,757,292,667 / 9,974,555,541 | 14,692,453,542 / 9,938,511,875 | 344,627 | 341,613 |

The summed mean increased by 1.263426 seconds. The two samples per version varied on this shared host, particularly for HideBad. They provide no reliable evidence of a compile speedup. HideBad emitted the same large-exponent warning in both versions. [ProofSize.lean](ProofSize.lean) sums `Expr.numObjs` for deserialized theorem values, counting sharing within each proof and including compiler-generated auxiliary theorems. This representation-dependent diagnostic fell from 541,314 to 534,719 objects. [Per-declaration counts](logs/terms.tsv)

## Five headline claims

The selection covers the common hierarchy, three reductions between corruption models, and the byte-level correctness claim. Each public theorem has a named proposition as its type. The following checks unfold those propositions through their quantified inputs, instance arguments, implications and goal restrictions. The witness imports the note's declarations directly. [Exact merged compiler output](VacuityCheck.log) · [Machine-readable summary](compress_summary.json)

### Common threshold data

[Audit.votes and Audit.run](VacuityCheck.lean#L10) use three machines and identity cards of type `Fin 3`, a two-of-three committee at label 7, one given holding with Boolean key `true`, Boolean messages, two Boolean votes, and a Boolean release mark. Public data, step coins and the extra command data are unit values. Setup initializes natural-number counters to zero. The external oracle type is `Empty` with unit replies and `Env.closed`. The ideal request type is also empty. The reductions use the finite instance for machine identities and the empty instance for the ideal interface.

Machines 0 and 1 sign the same request in run 0, then the program requests corruption of machine 2. [Audit.played](VacuityCheck.lean#L77) proves the returned votes, both counter increments, a logged corruption and a three-event trace under the adaptive one-committee model. The verifier accepts two matching votes and rejects a mismatched pair. This toy checks feasibility of the formal premises. It provides no cryptographic authenticity guarantee or positive forgery probability.

| Public theorem and expanded proposition | Premises and closed application | Scope |
|---|---|---|
| [Common.Threshold.hierarchy](build/local/Common/Threshold/Main.lean#L11) · [Hierarchy](build/local/Common/Threshold/Statement.lean#L20) | The shared scheme, adaptive one-committee model with cap 1, empty initial corrupt set, closed environment, run and first-vote marking with equality. `below` proves every tolerated set has size below its committee threshold. `approval14` checks 1 ≤ 4. `release34` checks 3 ≤ 4 and supplies `NoTokens` for the exceptional step. `strongAtTwo` instantiates the final chain. | Orders winning probabilities. The token condition applies to the release step. No small probability follows from the ordering alone. |
| [Common.Threshold.guessing](build/local/Common/Threshold/Main.lean#L15) · [Guessing](build/local/Common/Threshold/Statement/Guess.lean#L52) | Shared data, cap function constantly 1, corruption budget 1, level 2. `dealt` checks every step input and state for absence of key announcements. `oneCall` checks all reply paths and `usesBudget` excludes budget 0. `withDealer` supplies both proofs. | The static games on the right still need bounds. `Dealt` alone would permit no key at all. This setup supplies a specific holding. |
| [Common.Threshold.guessingSpared](build/local/Common/Threshold/Main.lean#L26) · [GuessingSpared](build/local/Common/Threshold/Statement/Adaptive.lean#L51) | The same cap, budget, level, environment and run. `withAnchor` needs only `oneCall` beyond the inputs and instances. The anchor appears inside the adaptive winning goal. `anchored` proves the given holding qualifies for every log and predicate. | The given-key disjunct suffices. This instance leaves the never-corrupted announcer branch untested. |
| [Common.Threshold.adaptiveOne](build/local/Common/Threshold/Main.lean#L37) · [AdaptiveOne](build/local/Common/Threshold/Statement/Adaptive.lean#L76) | `fixedCommittee` uses the full committee and cap 1. `distinct` and `covers` check injectivity and full image for every public output. `margin` and `fits` prove 1 < 2 and 2 ≤ 3. No separate path-budget premise occurs here. | The model excludes resharing and uses fixed cards. The level-0 goals use spared anchors. Level 1 uses bystander and silent anchors at approval and release. A given key meets all three. |

**Where the cryptographic work remains.** None of the four comparison theorems assumes an unforgeability conclusion as a premise. Their conclusions still contain game advantages. Applying them to a deployed scheme requires separate bounds for the underlying games and evidence that the scheme and model meet the stated restrictions. The toy run demonstrates premise satisfiability only.

### Fips204.correct

[The implementation theorem](build/local/Fips204/Proof/Claims.lean#L22) proves the `Correct` proposition exported by `Fips204.Main.correct`. [The statement](build/local/Fips204/Statement/Claims.lean#L82) quantifies over a stock parameter set, hash pair, loop bounds and key bytes. Its generation clause takes a seed and a successful key-generation equality. Its signing clause takes secret-key length, `Paired`, message or representative, randomness, context, object identifier and signature. Each of the four forms requires its own successful return.

- [external65](VacuityCheck.lean#L120) uses ML-DSA-65, the note's real SHAKE pair, bounds (221, 481, 298, 814), [Wycheproof signing case 7](build/local/Fips204/Witness/Vectors.lean), zero randomness of length 32, and empty context and identifier. The note's [kernel evaluation](build/local/Fips204/Witness/Run/Sign65.lean) supplies the vector computation. The witness retains the signature digest and discards the vector theorem's verification result. It obtains key lengths 1,952 and 4,032 and pairing from correctness, then uses the external signing branch to derive acceptance. The other three forms receive no independent positive vector in this audit.
- [sameKey, noAttempts and stopped65](VacuityCheck.lean#L133) set only `tries` to 0. Key generation is definitionally unchanged. The same generation clause supplies the secret-key length and pairing. For every message, randomness, context, identifier and signature, none of the four forms can return a signature. This includes contexts over 255 bytes, where the wrappers can report an error. The generation clause remains substantive.

`Paired` contains matrix expansion, bounds on the secret components, the rounding and public-key equations, and the public-key hash. Generation establishes those facts for the checked key. The successful-signing premise is where progress enters. Correctness gives no lower bound on its frequency. The zero-attempt control lies outside the note's Appendix C least bounds and illustrates the quantifier scope of this theorem.

## Reproduction

Run from this results directory. The bundled build tree contains the local imports. The dependency script checks the exact Git revisions from the note's manifest in the installed package cache. Set `LEAN_PACKAGES` to use another directory containing the pinned, built packages. The repository and its sibling standards note are read-only inputs.

```sh
python3 rank.py
python3 deps.py $(cat targets.txt)
python3 verify.py
zsh proofsize.sh
python3 summarize.py
```

For the witness alone, use `source env.sh` followed by `lean -DautoImplicit=false -Dlinter.deprecated=false VacuityCheck.lean > VacuityCheck.log 2>&1`. The recorded run exited 0. Two earlier evaluations of the signing vector were interrupted. The [successful single-worker vector build](logs/sign65-final.log) and the final witness use kernel checking throughout.
