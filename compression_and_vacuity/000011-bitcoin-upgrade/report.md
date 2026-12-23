# Bitcoin upgrade · Lean 4 proof and vacuity audit

**All 104 original theorems kept their exact types.** Three proof files went from 932 to 884 lines, a reduction of 48 lines (5.15%). All four Appendix A claims have concrete satisfying instances. The three payout theorems also admit a protocol where **every payout target is safe because no disabled run is possible**.

## What Lean established

[The witness file](VacuityCheck.lean) imports the note's actual `Solution` and `Witness.Cover`. The four public theorems wrap propositions defined in `Challenge.lean` lines 22–40. The audit expands those definitions to inspect the binders and premises. It calls each public theorem directly. [The combined stdout and stderr](VacuityCheck.log) contains only axiom reports, with [exit code 0](VacuityCheck.exit).

### The gap in the payout guarantee

In `Spec/Cover.lean` lines 199–207, `Safe P x d Δ b` means that every run satisfying `Disabled d Δ b` pays at least `x`. There is no existence clause. The following test extends the earlier `CoverScope.lean` idea to all three policies, with a signature requirement and a variable payout.

1. **The baseline has real choices.** In `Audit.Gap.P`, the called transaction is `true`. It requires a signature and pays one unit if mined. A different transaction, `false`, must appear at height 4 and accepts only the non-PQC witness `none`. `control` proves that two legal unswitched runs pay 1 and 0 respectively. The paying run settles the called transaction by height 1.
2. **The premises hold.** `covered`, `ordered`, `guarantee` and `exclusive` prove the protocol conditions. In particular, a spend of the called transaction requires a signature obtained from an earlier send. `threeClaims` instantiates each public payout theorem at 1 with exactly the same policies as the live tests below.
3. **Disabling rules out every run.** For any `d.c + d.valid < 4`, legality forces the unrelated transaction into block 4. The cutoff requires a PQC witness there. The only PQC witness is `some true`, which cannot complete that transaction. `noRun` proves the contradiction without using relay or timing arguments.
4. **The stronger conclusion is vacuous.** `allTargets` proves all three safety predicates for every natural number by eliminating the impossible run. `separates` proves `¬ Guarantees P 2 2 2 ∧ Safe P 2 notice 2 0`. The headline theorem is invoked at 1 only. Safety at 2 follows independently from emptiness.

This is an existence gap in the specification. The example satisfies the conditional theorems. For a claim of operational availability, pair `Safe` with `∃ r : Run P, Disabled d Δ b r` for the same parameters. For a claim about a particular payment, also require the event and call in that run. A single idle run would give little evidence about that payment.

### Premise audit and positive witnesses

The four claims are the complete Appendix A group, listed first in `lean/README.md`. They cover all three timing policies and the supporting unswitching result. The audit is limited to this group. The live protocol is `Penalty.contract {δ := 6}` with all defect flags false, from `Witness/Penalty.lean`. Its sweep competes with the penalty, and its payout depends on the mined transactions. Each policy has `x = 1`, `Δ = 2`, cutoff `c = 1` and `valid = 0`.

All three payout claims quantify over a protocol `P`, a target `x`, a delay `Δ` and a disabling policy `d`. Each requires these three protocol facts, proved by `Penalty.covered`, `Penalty.ordered` and `Penalty.guarantees` in the live examples.

| Shared premise | What the caller must supply |
|---|---|
| `Covered P` | For every legal run and call, the party can make a PQC backup at call height. Every legal run has a legal unswitched run with the same outline. This last condition concerns ordinary legality and does not assert disabled feasibility. |
| `Ordered P` | Ancestry is well-founded. Every ancestor of a called transaction is already settled or called no later than that transaction. |
| `Guarantees P x Δ D` | For any legal unswitched run and common height, payout is at least `x` if each call settles within `Δ`, or is pending at that height and settles within `D`. The ordinary payout bound is an input. Both tested allowances, 2 and 3, are below the sweep delay 6. |

| Public theorem | Remaining parameters and every policy premise | Concrete observation |
|---|---|---|
| `cover_notice` | `a = 0`, `D = Δ = 2`. Both `a ≤ c` and `a + Δ ≤ c + 1` hold. Replacement is off, `Alone` applies to non-PQC witnesses, and `Shields a` holds with lag 1 and shielding always on. | `withNotice` applies the theorem to a run from `Penalty.run_exists`. A cheat at 0 is followed by a mined PQC penalty at 1. Payout equals 1. |
| `cover_no_notice` | `D = 3`, so `2 * Δ ≤ D + 1` is tight. Lag is zero and replacement is off. The switch is at `c`. Neither exclusivity nor shielding is required. Shielding is off. | `withoutNotice` uses `Penalty.run_takes_allowance`. The call and ECC send occur at 0, the backup is sent at 1, settlement has not occurred by 2, and the penalty is mined at 3. The run receives at least 1. |
| `cover_replacement` | `a = 1`, `n = 0`, `k = 1`, `D = Δ + k = 3`. Hence `c = a + n` and `Δ ≤ n + k + 1`. Replacement is on, `Alone` applies to PQC witnesses, and `Shields a` holds with lag 1 and shielding always on. | `retryDisabled` instantiates `Penalty.disabled` with a node holding ECC at 0 and PQC from 1, before eviction at 2. `withReplacement` proves both sends, mining at 3 and payout at least 1. |

**The fourth theorem has a different conclusion.** `cover_second_part` quantifies over `P` and a run `r`. It requires `Able P` (usual witness available at every call), `r.Legal` and `Discreet P r`. Legality includes consistency, caused events, valid spends, learning mined preimages, permitted sends and answering calls. Discretion requires that backup preimages are usual or already seen, an owned one-time key has no two distinct seen messages, and an owned backup signature completes only its intended transaction. `discreetRetry` discharges each condition on the concrete replacement run. `secondPart` proves that this run really switched and obtains a **different**, legal unswitched run with identical events and block transaction sets. Witnesses and sends may differ. This conclusion is existential, so it cannot follow by quantifying over an empty set of output runs.

### Where cryptography and liveness enter

- `Run.Has` and `Run.Spends` in `Spec/Cover.lean` lines 82–88 implement ideal possession rules. A signature is usable if seen, if the key is outside the party's ownership, or if a one-time key has exposed two distinct messages. The model has no probabilistic forgery experiment here. `Alone` explicitly requires an earlier party send of the relevant class for a called spend. It is proved for the penalty contract within that model. Applying the result to concrete signatures would require separately justifying the possession and exclusivity rules.
- `Discreet.whole` supplies transaction binding, and `Discreet.once` supplies the one-time-use discipline. `Covered.unaided` supplies backup availability. The fourth theorem derives the outline-preservation step when its conditions hold across legal runs. It does not establish these cryptographic or operational premises for deployed software.
- `Disabled` requires legality, the cutoff, a pair of node histories satisfying `Nodes`, and the exact `Switches` rule. Node origin, acceptance, retention, eviction, rival handling and conditional confirmation are model assumptions. In particular, `Nodes.confirm` supplies bounded confirmation under sustained holding conditions. `Disabled.pays` uses the derived timing bound and transfers the baseline guarantee through `Covered.harmless`. Neither confirmation nor baseline payout proves that compatible histories exist.

## Compression and verification

I ranked files under `lean/Proof/` by physical lines and selected ranks 1, 4 and 7 for agreement with the byte-level reference, the cover claims, and repeated encoding proofs. Specifications and witness files were excluded from this ranking. Counts include comments and blank lines. All three replacements keep the original imports and module names.

| Module | Rank | Theorems | Lines before → after | Saved | Median compile seconds before → after |
|---|---:|---:|---:|---:|---:|
| [Proof.Shrincs.Fips205](compressed/Proof/Shrincs/Fips205.lean) | 1 | 65 | 460 → 446 | 3.04% | 14.299540959 → 13.599618125 |
| [Proof.Cover](compressed/Proof/Cover.lean) | 4 | 22 | 266 → 249 | 6.39% | 9.972526750 → 7.622509167 |
| [Proof.Encoding](compressed/Proof/Encoding.lean) | 7 | 17 | 206 → 189 | 8.25% | 9.089884208 → 7.035594375 |
| **Total** | | **104** | **932 → 884** | **5.15%** | **33.361951917 → 28.257721667** |

- **Fips205** applies the same argument to all six address fields, uses the specific recursive equations with explicit parameter sets, and handles the remaining checksum positions by interval cases.
- **Cover** eliminates settled and accepted alternatives directly, narrows the exclusivity argument to the held witness, and constructs the unswitched mining witness with a single conditional.
- **Encoding** adds one private lemma, `boundary`, to turn equality of encoded prefixes and tails into component equalities. It replaces repeated field-by-field cancellation in outputs, prevouts, tags and sighash columns. It introduces no axiom.

The source shrank from 54,989 to 54,125 bytes. [ProofSize.lean](ProofSize.lean) also counts distinct subexpressions with Lean's `Expr.forEach`, separately for every theorem value in each compiled module, including generated auxiliaries. The [counts](evidence/proof_size.tsv) fell from 126,480 to 123,303 in Fips205, 36,795 to 34,759 in Cover, and 36,406 to 35,841 in Encoding. The total fell from 199,681 to 193,903 (2.89%). This measure counts shared expressions once within a theorem and again across theorems. It does not measure memory or kernel runtime.

### Evidence and reproducibility

Lean 4.34.1 on arm64 macOS, note repository commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`, Mathlib pin `d13f23b723b8a846827a245b89c10fc7d3f11612`. All builds used copied sources in this directory. The offline configuration and cache index came from the previous local audit of this note. [Source status](source-status.log) was clean.

[bench.py](bench.py) verifies the baseline files against the original source, then runs fresh Lean processes with three threads and both implicit-creation options disabled. Each run elaborates the source and emits an olean with the original module name. Cached imports, process startup and output writing are included. Dependency building, axiom printing and replay are excluded. Each pair ran in original–compressed, compressed–original, original–compressed order. Totals sum module medians. Other jobs ran concurrently on the machine, and individual runs varied widely. These observations do not establish a reliable speedup.

| Module | All three timings per version in nanoseconds | Exact type comparison and replay | Axioms before and after |
|---|---|---|---|
| Fips205 | [samples](evidence/Proof/Shrincs/Fips205/timings.json) | [65 matched](evidence/Proof/Shrincs/Fips205/compare.log) | [before](evidence/Proof/Shrincs/Fips205/beforeAxioms.log) · [after](evidence/Proof/Shrincs/Fips205/afterAxioms.log) |
| Cover | [samples](evidence/Proof/Cover/timings.json) | [22 matched](evidence/Proof/Cover/compare.log) | [before](evidence/Proof/Cover/beforeAxioms.log) · [after](evidence/Proof/Cover/afterAxioms.log) |
| Encoding | [samples](evidence/Proof/Encoding/timings.json) | [17 matched](evidence/Proof/Encoding/compare.log) | [before](evidence/Proof/Encoding/beforeAxioms.log) · [after](evidence/Proof/Encoding/afterAxioms.log) |

[Compare.lean](Compare.lean) reads both compiled modules separately, checks matching imports, theorem names, universe parameters and strict `Expr.equal` types including binder names and annotations, and replays the compressed constants through Lean's kernel with only their imports loaded. [verify.py](verify.py) checks the source inventories and runs `#print axioms` on every original and compressed theorem and the new private helper. **Zero sorry uses.** The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`, or subsets thereof.

[The integration check](integration.log) installs all three replacements together into a separate build tree, rebuilds affected imports through `Solution` and `Witness.Cover`, then repeats the witness check. Its [output](evidence/integrated/VacuityCheck.log) matches the baseline log byte for byte.

Run from the results directory with the prepared local dependencies. The first command alone checks the witness file. The remaining commands repeat the measurements and verification, replacing the corresponding evidence files.

```sh
bash check.sh VacuityCheck.lean
python3 bench.py
python3 verify.py
python3 integrate.py
bash check.sh --run ProofSize.lean evidence/Proof/{Cover,Encoding,Shrincs/Fips205}/{before,after}.olean
```

For a fresh results directory on this host, copy the scripts, Lean files, compressed tree, toolchain file, offline configuration, cache index and baseline witness log, then run `bash prepare.sh` and `bash build.sh` first. These require the local note checkout and pinned Mathlib archives.
