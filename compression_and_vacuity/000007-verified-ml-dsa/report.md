# ML-DSA-65 proof compression and vacuity audit

**233 lines removed out of 1,430 (16.29%).** Lean 4.34.1 checked all 149 original source theorem types for exact equality. Both modules passed kernel replay. All five selected claims have inhabited premises. One concrete boundary matters for callers. In external signing mode, a six-byte input satisfies `Fit` and leads to an empty reply on both processor models.

The audit covers ML-DSA-65 and the shared finite-type module. I selected the two longest files by physical line count among 1,349 Lean sources in the note. The source tree was read only. The copies preserve module names under [original](original/) and [compressed](compressed/).

## Compression and build measurements

| Module | Lines before | Lines after | Saved | Reduction | Wall seconds before | Wall seconds after |
|---|---:|---:|---:|---:|---:|---:|
| [65/Fips/Encode.lean](compressed/Fips/Encode.lean) | 731 | 625 | 106 | 14.500684% | 3.088502167 | 2.7020176875 |
| [common/Basic/Finite.lean](compressed/Basic/Finite.lean) | 699 | 572 | 127 | 18.168813% | 1.3123580625 | 1.467482 |
| Both modules | 1,430 | 1,197 | 233 | 16.293706% | 4.463480667 | 4.175008771 |

Each line count includes comments, blank lines and private helpers. Source bytes fell from 34,694 to 32,323 for Encode and from 28,432 to 24,329 for Finite. These are source measurements. They do not measure kernel proof term size.

- **Encode** shares successful decoder case analysis through private lemmas `row_step` and `decoded`. The proof of `ones_eq` now uses sortedness, equality of membership and uniqueness of a sorted permutation. `filter_update_le` uses set inclusion to bound the length of a duplicate-free filtered list.
- **Finite** uses pairwise relations to transport duplicate-freeness through maps. If an element were missing, prepending it would contradict the assumed length bound. Induction with simplification handles repeated sum, product and polynomial identities.

[benchmark.py](benchmark.py) ran separate Lean processes on arm64 macOS with `-j1`, `LEAN_NUM_THREADS=1`, async elaboration disabled, the note's other compiler flags, and identical prebuilt imports. Wall time covers launching Lean through writing the olean and exiting. It excludes building imports, axiom printing and replay. After one warm-up per version, four measured rounds used original first, compressed first, compressed first, original first. Each module row is the median of its four runs. The total is the median of the four within-round sums. [Raw nanoseconds, CPU seconds and SHA-256 hashes](timings.json) and the [run log](logs/benchmark.log) retain the measurements. Finite compiled more slowly in the median. Wall times varied substantially on the shared machine, so the timing difference is inconclusive.

## Statement and axiom checks

[Compare.lean](Compare.lean) reads both olean files, checks theorem status and universe parameters, then calls `Lean.Expr.equal` on the complete elaborated types. This compares binder names and annotations too. The named source declarations matched in order. Another 34 non-private theorem declarations, including generated equation lemmas, also matched.

| Module | Source theorems | Other matching types | New private lemmas | Evidence |
|---|---:|---:|---:|---|
| Encode | 58 | 18 | 2 | [types](logs/Encode.types.log) · [before](logs/Encode.original.axioms.log) · [after](logs/Encode.compressed.axioms.log) |
| Finite | 91 | 16 | 0 | [types](logs/Finite.types.log) · [before](logs/Finite.original.axioms.log) · [after](logs/Finite.compressed.axioms.log) |

[audit.py](audit.py) appended `#print axioms` to separate [check copies](checks/) and verified 183 original and 185 compressed results. **Zero sorry, zero nonstandard axioms.** The only dependencies were subsets of `propext`, `Classical.choice` and `Quot.sound`. Individual dependencies changed. For example, `injOn_of_nodup_map` now uses choice and `weightTo_mono` now uses no axioms. [Kernel replay](logs/replay.log) passed for both versions against their imports.

## Five headline claims

The declarations in `common/Solution.lean` have closed types of the form `MlDsa.Claim.<name>`. Their premises become visible by unfolding the definitions in `common/Challenge.lean`. The [witness file](VacuityCheck.lean) applies the original theorems. [Combined compiler stdout and stderr](VacuityCheck.log) contains 24 clean axiom reports, covering the five claims and all 19 witness theorems. Compilation exited 0 and [kernel replay](logs/witness-replay.log) passed.

### 1. Classical unforgeability

`Claim.unforgeable` (line 22) quantifies over a callee `X` and requires `Plays (signer entry) entry X`. For every architecture and shell, entry, input list, oracle and event list, a terminating `Runs` trace must be given by `X`. This implication alone puts no constraint on nontermination (`common/Runs/Play.lean`). `played` uses the note's canonical `Processor.Finite.calls` via `Proved.playable`. `game` obtains an admissible shell from `Proved.carried` and uses its implementation guarantee and the fault-free keygen case to exhibit an actual trace and matching `Gives` result for that same shell.

`Secure` unfolds to `Bound` (`65/Signer/Stmt.lean`, lines 31–36). It quantifies over the strong/weak flag, classical client `A` and natural counts `q,k,n`. Its four hypotheses bound disallowed calls by 0, explicit oracle commands by `q`, key requests by `k` and signing or repeat commands by `n` on every response path. `client` requests a key and a signature on key 0, then returns a different message and a 3,309-byte candidate. `game` proves all four budgets at `(q,k,n) = (0,1,1)`. The shell is valid and the signing message is below the game limit of 2³¹ bytes. `boundApplied` specializes the probability inequality for both flags and architectures, with one key in the sum and `c = 786432`. No successful forgery is claimed.

**Where hardness enters.** The explicit reduction's MLWE advantage and SelfTargetMSIS success remain on the right of the inequality, along with MSIS success in the strong case and the stated error terms. The solver's query budget is part of the conclusion. No premise asserts that the client loses. A numerical security guarantee still needs bounds on those advantages for the relevant resources. The witness establishes applicability of the reduction.

### 2. FIPS correctness

`Claim.correct` (line 139) binds oracle `O`, seed `ξ`, keys `pk,sk`, message `M`, coins `rnd` and signature `σ`. It requires `Gives` for key generation returning `some (pk,sk)` and for signing returning `some σ` under the same oracle and secret key. `generated` and `signed` instantiate the note's `Witness.keys` and `Witness.signs` from `65/Pins/Honest.lean`. The seed is bytes 0 through 31, coins are 32 copies of 165 and the message is `[0,0,76,101,97,110]`. The keys are `pk₀,sk₀` and the signature is `first.sig`. `accepted` applies `Proved.correct` directly to those two proofs.

The test oracle `echo` yields zero matrix and secret coefficients, with an accepted first attempt. It is deterministic and specially constructed. The public key, private key and signature have lengths 1,952, 4,032 and 3,309. This is an inhabited successful transcript. Correctness assumes successful generation and signing, so it does not establish how often they succeed or give a successful transcript for SHAKE. The note treats completeness separately.

### 3–5. Binary key generation, signing and verification

All three conclusions contain another implication. `Ends.Computes` (`common/Runs/Carry.lean`, line 39) quantifies over oracle, place, leftover-state function and initial state. It requires `Ready` for the call with `ideal = false`. `Call.Ready` (`common/Processor/Call.lean`, line 37) checks the entry address, lengths, image and alignment, callback table, input arrays, registers, stack, return address, permitted memory ranges and external addresses. `finish` and `verifyRun` use `Proved.premises` to obtain places and states for the chosen byte strings, discharging its extra 2³²-byte size bound. `Completed` retains readiness, a terminating trace, the claimed result after removing leakage and a final clearing event. We take `junk = id` and `O = keccakOracle`. The proofs quantify over both x86-64 and AArch64. These are modeled executions proved to exist, without running native binaries.

| Claim and line | All outer parameters and premises | Witness and scope |
|---|---|---|
| `keygen`, 92 | Architecture and seed. `Fit` requires exactly `[[],[],[],ξ]`, 32 seed bytes and each below 256. | `keyFit` and `keyRun` use the increasing seed. The result maps `none` to two empty strings at a loop bound. |
| `sign`, 95 | Architecture, quick and external flags, message, private key and coins. `Fit` requires `[[],M,sk,rnd]`, all strings byte-valued, 4,032 key bytes and 32 coin bytes. | `signFit` holds for all flag pairs. `signRun` exercises ordinary signing with both flags false and a generated key. `emptyRun` checks the separate external branch. |
| `verify`, 102 | Architecture, public key, message and signature. The only outer tests are `IsBytes` for these three strings. | `pkValid`, `msgValid`, `sigValid` and `readable` reach the full-length branch. `verifyRun` retains the signature reveal. Only `some true` maps to 1. Rejection and stream exhaustion both map to 0. |

**Specification boundary.** `Fit` (`65/Signer/Mid.lean`, line 14) does not require 64 bytes in external mode. `shortExternal` proves that the six-byte message fits with the generated private key while selecting `none`. `emptyRun` then applies the binary signing theorem and proves a ready, terminating execution whose only event after filtering leakage is `.reply [] []`. This is an explicit refusal branch, consistent with the specification. A caller needing a signature must distinguish it from success. The ordinary binary examples use the echo-generated key material as inputs. The SHAKE claims prove correspondence to the SHAKE computation and do not assert acceptance of the echo transcript under SHAKE.

## Reproduction and scope

Run from this results directory with the pinned Lean toolchain. [deps.py](deps.py) reads the original note and neighboring standards sources to build the compression dependencies locally. The full witness uses the existing ML-DSA-65 dependency cache from `../../../megaswarm/000007-verified-ml-dsa/results` and its Mathlib path. [Source comparisons](logs/source-comparison.log) matched the shared, common and 65 trees and all three neighboring dependency source trees. Both original module oleans and a freshly recompiled `Solution.lean` were byte-identical to the cached versions. The entire transitive project was not rebuilt with the compressed files.

```sh
python3 deps.py Fips.Encode Basic.Finite
python3 benchmark.py > logs/benchmark.log
python3 audit.py > logs/audit.log
bash replay.sh > logs/replay.log 2>&1
bash verify_cache.sh > logs/source-comparison.log 2>&1
bash witness.sh
source env.sh
LEAN_PATH="$PWD/witness:$PWD/solution:$LEAN_PATH" "$(lean --print-prefix)/bin/leanchecker" -v VacuityCheck > logs/witness-replay.log 2>&1 && echo 'kernel replay passed' >> logs/witness-replay.log
python3 summarize.py
```

The exact compiler invocations and flags are in the scripts. [Machine-readable summary](compress_summary.json) includes per-module results.
