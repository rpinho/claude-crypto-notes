# Stage 4 Lean verification

**PASS · 23 December 2026**  
All three tracks rebuilt successfully. Lean checked all 15 project files with warnings treated as errors. The 119 named theorems each have one matching axiom report. The source scan found **zero `sorry` occurrences, zero custom axioms and zero proof placeholders**.

| Track and original log | Lean | Files | Theorems | Matched reports | Kernel replay | `sorry` |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| [Ethereum Casper FFG](../ethereum_casper_ffg/results/verify.log) | 4.37.1 | 6 | 22 | 22/22 | 5/5 | 0 |
| [Solana Tower BFT](../solana_tower_bft/results/verify.log) | 4.37.1 | 7 | 44 | 44/44 | 6/6 | 0 |
| [Starknet FRI](../starknet_fri_soundness/results/verify.log) | 4.34.1 | 2 | 53 | 53/53 | 1/1 | 0 |
| **Total** | | **15** | **119** | **119/119** | **12/12** | **0** |

The replay counts cover library modules. The three remaining files are executable audit drivers. [summary.json](summary.json) records each theorem’s source file and line, audit line, original log line and exact axiom list, along with SHA-256 hashes for the inputs and logs.

## What the proofs establish

**Ethereum Casper FFG.** With fixed stake, [`Casper.accountable_safety`](../ethereum_casper_ffg/Casper/Safety.lean#L57) shows that conflicting finalizations imply at least one-third slashable stake. [`Casper.plausible_liveness`](../ethereum_casper_ffg/Casper/Liveness.lean#L137) constructs two cooperative rounds that finalize a previously unjustified checkpoint at epoch `now + 1`. It assumes a valid, nondeadlocked history, an honest quorum and an extendable fork. This is an existence result with no network deadline. The [three-validator witness](../ethereum_casper_ffg/Casper/Witness.lean#L60) attains exactly one-third and lets the two remaining validators finalize at epoch 5.

**Solana Tower BFT.** [Rooted or live quorum protection](../solana_tower_bft/Tower/Safety.lean#L69) forces at least one-third of stake to breach a lock for a conflicting quorum. Well-formed towers give fresh optimistic support this protection through slot `a + 2`, inclusive. **The bound can expire.** In the [checked counterexample](../solana_tower_bft/Tower/Examples.lean#L125), both branches receive 100 of 150 stake and only 7 stake breaks a lock. The separate [switch theorem](../solana_tower_bft/Tower/Safety.lean#L124) gives a tight 7/150 bound for the model’s inclusive 38% test with signed evidence and protection through the evidence horizon. The replay measures lock breaches under fixed stake. It makes no claim about penalty enforcement.

**Starknet FRI.** For a single binary fold, [`Fri.query_count`](../starknet_fri_soundness/Fri.lean#L352) counts exactly `qV − S` rejecting challenge–point pairs for two fixed words, where `q` is the field size, `V` counts unequal input pairs and `S` counts those with unequal slopes. [`Fri.proximity_bound`](../starknet_fri_soundness/Fri.lean#L453) allows the comparison polynomial to depend on the challenge. If every degree-`< 2d` codeword differs from the fixed input in more than `4t` symbols, at most one challenge puts the fold within `t` symbols of the degree-`< d` code. The [five-element field example](../starknet_fri_soundness/Fri.lean#L535) attains one exceptional challenge. Multi-round composition and deployed verifier behavior remain outside the proof.

## Axiom audit

Every dependency was in the allowlist. The rows below group theorems by their **exact** `#print axioms` output.

| Dependencies | Casper | Tower | FRI | Total |
| --- | ---: | ---: | ---: | ---: |
| None | 1 | 1 | 0 | 2 |
| `propext` | 1 | 2 | 0 | 3 |
| `propext`, `Classical.choice` | 0 | 4 | 0 | 4 |
| `propext`, `Quot.sound` | 0 | 2 | 0 | 2 |
| `propext`, `Classical.choice`, `Quot.sound` | 20 | 35 | 53 | 108 |

[`Casper.safe_cast`](../ethereum_casper_ffg/Casper/Liveness.lean#L79) and [`Tower.pop_sub`](../solana_tower_bft/Tower/Invariants.lean#L22) have no axiom dependencies. No report contained `sorryAx`. The scan of all project Lean files found no `sorry`, `admit`, `sorryAx`, `axiom` or `native_decide` tokens.

## File coverage and reproduction

Counts include explicit named `theorem` declarations, including the attributed `Tower.reinforce_length`. The inventory excludes generated files and third-party packages under `.lake`.

| Track | Library files and theorem counts | Audit driver and command count |
| --- | --- | --- |
| Casper | `Casper.lean` 0 · [Casper/](../ethereum_casper_ffg/Casper/) `Model.lean` 4, `Safety.lean` 4, `Liveness.lean` 8, `Witness.lean` 6 | [Verify.lean](../ethereum_casper_ffg/Verify.lean) 22 |
| Tower | `Tower.lean` 0 · [Tower/](../solana_tower_bft/Tower/) `Model.lean` 2, `Invariants.lean` 17, `Audit.lean` 7, `Safety.lean` 11, `Examples.lean` 7 | [Verify.lean](../solana_tower_bft/Verify.lean) 44 |
| FRI | [Fri.lean](../starknet_fri_soundness/Fri.lean) 53 | [Audit.lean](../starknet_fri_soundness/Audit.lean) 53 |

1. Stage 4 ran each project's verification script in a temporary copy with an empty project build directory, preserving the original logs. Run `./verify.sh` in Casper or Tower and `python3 verify.py` in FRI to regenerate the corresponding log. Casper and Tower import Std. FRI reused cached dependencies. Its Mathlib checkout matched the pinned commit `d13f23b723b8a846827a245b89c10fc7d3f11612`, and all five hashes in its original log matched the files on disk.
2. Every file passed `lake env lean -DwarningAsError=true <file>`. Kernel replay passed with `lake env leanchecker -v <module>` for `Casper`, `Tower` and `Fri`. The Casper script includes replay. Stage 4 ran it separately for Tower and FRI.
3. A second audit generated `#print axioms` commands directly from namespace-qualified source declarations. Each name and dependency list matched the driver, original log and fresh run, with no missing, duplicate or extra entries. The transcripts differed only in build progress and timings. Casper’s four printed statements and Tower’s evaluated traces reproduced exactly.
