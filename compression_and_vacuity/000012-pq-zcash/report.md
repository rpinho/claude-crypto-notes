# 000012-pq-zcash • Lean proof compression and vacuity audit

**All 310 named theorem types match exactly.** The two largest proof files fell from 5,237 to 5,110 lines, a saving of 127 lines (2.4251%). Both versions passed Lean kernel replay. The audit found two ways to make a conclusion trivial in the models. A nonempty event can have zero mass, and an agreement threshold can exceed the number of available points. The witnesses also exhibit positive events in both models.

## Compression results

The [source inventory](logs/inventory.tsv) ranks files by physical lines and counts named theorem and lemma declarations. Every larger intervening file was a generated circuit data module with zero such declarations. Both selected modules depend only on Mathlib and Lean. The compressed copies retain their original imports, definitions, comments and embedded axiom checks. Neither imports its original.

| Module under the note’s lean directory | Named types | Changed proof expressions | Before | After | Saved | Reduction |
|---|---:|---:|---:|---:|---:|---:|
| [systems/ranked-records-ledger/DeterministicCore.lean](compressed/DeterministicCore.lean) | 190 | 19 | 3,207 | 3,141 | 66 | 2.0580% |
| [short-proofs/hidden-hash-call-proof/PinGadget.lean](compressed/PinGadget.lean) | 120 | 14 | 2,030 | 1,969 | 61 | 3.0049% |
| **Combined** | **310** | **33** | **5,237** | **5,110** | **127** | **2.4251%** |

Line counts use the entire source and count newline bytes. Percentages divide lines saved by original lines. The [compiled comparison](logs/comparison.log) lists each changed proof expression. An expression change alone says nothing about its size.

- In `DeterministicCore`, `NegativeCases.ev29` uses the verified bounded evaluator and a seven-input Boolean calculation in place of 25 wire equalities. The probability proofs compose monotonicity, subadditivity and individual bounds directly. Rank, truncation and tree proofs reuse existing lemmas.
- In `PinGadget`, one induction in `axis_bound` handles binary and ternary axes. A private counting lemma serves both `twist_sound` and `stage`. The public `stage` stays in its original section to preserve even Lean’s generated instance binder names. The Gram dual construction reuses `gram_inj`.

### Compilation

| Module | Original wall seconds | Compressed wall seconds | Original CPU seconds | Compressed CPU seconds |
|---|---:|---:|---:|---:|
| DeterministicCore | 6.357943167 | 6.627081041 | 10.755105 | 11.336528 |
| PinGadget | 34.799040416 | 28.213996209 | 38.054850 | 49.963267 |
| **Sum** | **41.156983583** | **34.841077250** | **48.809955** | **61.299795** |

Each cell reports one successful direct compilation of the indicated final source. [benchmark.py](benchmark.py) runs the targets serially, times process launch through exit with a monotonic clock and records child user plus system CPU time. The command includes writing the olean and the existing print commands. Dependencies were precompiled. The separate type comparison, replay, exhaustive axiom checks and witness build are excluded. The shared host had variable load. CPU time increased in both cases, so the lower aggregate wall time establishes no reliable speedup. The four JSON records under [logs](logs/) contain nanoseconds, source digests, flags and exit codes.

### Verification

Lean 4.34.1, commit `5045d0056413266e57c625dcd7c365b10e377c52`, used the note’s pinned Mathlib manifest at revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. All builds and edits were confined to this results tree. Both [baseline sources](original/) matched the note byte for byte on final comparison.

1. [names.py](names.py) checks the complete named source theorem inventory in both versions. [Compare.lean](Compare.lean) reads each pair of oleans separately, requires both constants to be theorems and checks universe parameter lists and strict `Expr.equal` on their types. This checks binder information and names as well as the proposition.
2. `leanchecker` replayed the declarations of both modules against their imports, including private helpers. See the [original](logs/original.replay) and [compressed](logs/compressed.replay) logs.
3. Separate `#print axioms` runs cover every named theorem in [original core](logs/DeterministicCore.original.axioms), [compressed core](logs/DeterministicCore.compressed.axioms), [original gadget](logs/PinGadget.original.axioms) and [compressed gadget](logs/PinGadget.compressed.axioms). All 620 results used subsets of `propext`, `Classical.choice`, `Quot.sound`. There are zero admissions. The two new private lemmas are also covered transitively by their public callers.
4. [VacuityCheck.lean](VacuityCheck.lean) compiled with exit code 0 against the originals and again against the compressed core. [VacuityCheck.log](VacuityCheck.log) contains the exact combined stdout and stderr of the original run. The [second log](logs/VacuityCheck.compressed.log) is byte-identical. All 16 printed axiom checks passed.

## Premise audit

The five targets comprise three results featured in the note’s Lean index under the polynomial-multiplier test and two Theorem 1 bounds named in the ranked-records README. The three polynomial results give related presentations of the same test. This scope covers the named models only. It does not establish an end-to-end claim for a deployed ledger.

### 1. DeterministicCore.break_bound

[Original lines 1297–1358 and 1892–1907](original/DeterministicCore.lean) define the measure interface, game and bound. [CompilerAudit.massContrast](VacuityCheck.lean#L21) instantiates the actual theorem twice.

- The type bundle is `NonvacuityRuns.τ`, positions are `Fin 3` with its finite enumeration, and the run space is `Unit`. The game is `CoreInstances.game1 nu1`. Its tagged object has statement `(true, 1)`, roots `h1`, proof `true`, and a concrete violation certified by `brk1`.
- The `World` witness comes from `world1`. It supplies the evaluator, link key, sibling data, coins, well-formedness, locality, correct evaluation under decryption, address lengths and equivalence between satisfaction and the actual circuit predicate `CC`. Changing only weights preserves all these fields.
- The five real budgets and `Game.Crypto` are explicit. In the positive case they are `(0, 0, 0, 0, 1/10)`. The break has mass **1/10**, under the theorem’s **3/10** bound. The measure of the entire singleton is also 1/10. This is unnormalized mass.
- In `zeroGame` both the initial and every position-specific set function assign zero everywhere. `zeroCrypto` discharges all five inequalities at zero. Lean proves that the sole run still belongs to the break event, the whole space has mass zero and the theorem bounds the event by zero.

**Interpretation.** The note explicitly permits a monotone subadditive set function with empty-set mass zero. The example refutes an inference from zero mass to an empty event. For a probability reading, supply a probability law appropriate to the experiment. Inferring impossibility from zero probability would additionally require positive mass on every relevant outcome in a finite model.

### 2. DeterministicCore.extraction_bound

[Original lines 1913–1930](original/DeterministicCore.lean) add the following premises to the same type, finite positions, game, world and five bounds. [CompilerAudit.positiveExtraction](VacuityCheck.lean#L42) takes the actual output `nu` and corresponding positive world from `nonvac_extract_break`. This witness need not use the specific `nu1` above.

| Additional inputs | Discharge |
|---|---|
| `HT`, `pth`, `hT` | The array is its own root, paths are unit values, and each opening holds by reflexivity. |
| `yA`, `hA`, `piA`, `DA` | Constant functions at `(true, 1)`, `h1`, `true`, and `h1` respectively. The note supplies both acceptance and badness. |
| `hB` for every run and every returned break tuple | The extractor actually returns a break. Constructor injectivity identifies all four output fields with the game’s fields. The same equality excludes every base result. |

The missed-base event contains the run. Lean proves its mass is **1/10** and applies the bound **3/10**. Thus the output-alignment implication has a realized antecedent.

**Where the hard assumptions enter.** Both bounds take `Game.Crypto` as input. Its five fields bound verifier acceptance without outer success (`hZ`), the change in win mass between experiments (`hI`), outer success without a satisfying extracted witness (`hE`), collisions (`hH`) and closure errors (`hC`). In particular, the batch extraction error is supplied in `hE`. The deterministic extractor and the union bound still do substantive work. Neither theorem derives the five budgets for concrete primitives. The toy world uses an ideal evaluator and a tag verifier. The output-matching condition `hB` is a further obligation for any instantiation.

### 3–5. The polynomial test

[Statements.lean lines 23–43](deps/Statements.lean#L23) and [PowerBound.lean lines 10–19](deps/PowerBound.lean#L10) supply the actual statements. [RowAudit](VacuityCheck.lean#L63) instantiates all three with the full field of five elements, offset zero, and two different rows, `x³` and `x³ + x`.

| Theorem | All parameters and premise checks | Kernel-checked conclusion |
|---|---|---|
| `PolyMultLevels.basic_powers_form` | Base and challenge fields are both `ZMod 5`, with primality by decision, finite challenge field, identity algebra and infinite extension given by its algebraic closure. Lean supplies both extension algebras and the scalar tower. Domain size 5, k = 2, r = 1, w = 2, A = 5. Both positivity premises hold. `independent` proves linear independence and degree below 2 for 1 and X. The agreement lower bound is 5. The extra common-denominator disjunction holds via k + 3r = 5. | 0 < failure probability ≤ 4/25 |
| `PolyMultLevels.basic_uniform_form` | Same fields, algebra instances, domain, basis, k, r, A, fixed offset and rows. The row index is the finite nonempty type `Fin 2`. The k and agreement inequalities are unchanged. The helper `reindex` identifies two finite enumerations by subsingleton equality. | 0 < failure probability ≤ 1/25 |
| `TowerLevels.plain_power_bound` | Same base and challenge fields, finite challenge field and identity algebra. The explicit domain, offset and rows are defined over field elements. The width is positive, both threshold inequalities hold at equality, and the basis is independent with natural degrees 0 and 1. This form has no extension-field or positive-k premise. | 0 < exceptional seed count ≤ 100 out of 625 |

**Why the events are nonempty.** The power seeds `[(1, −1), (0, 1)]` and uniform coefficient rows `[(1, 0), (−1, 0)]` produce multipliers 1 and −1. Their combination is −X on all five points, with degree below 3. The first row prevents a common denominator by the note’s `conclusion_can_fail` lemma. The file constructs the agreement and derives the contradiction, then uses `Pr_pos` and the actual headline bounds. The two binomial factors in the powered count both equal one.

**Executable cross-check.** The final two evaluations enumerate all 625 choices in each experiment. For linear multipliers the cubic and quartic coefficients vanish exactly when their two coefficient pairs sum to zero. A polynomial of degree at most four is determined by these five points. Enumeration gives **81** power choices and **25** uniform choices satisfying cancellation. These exact counts come from execution. The kernel proofs establish positivity and the bounds in the table.

**Vacuous threshold.** All the lower bounds still hold at A = 6. [RowAudit.unreachable](VacuityCheck.lean#L133) proves that every multiplier satisfies `Basic` then, because no subset of five points has size six. Applications seeking a reachable agreement case should also require A ≤ domain size. These results concern fixed rows and uniform finite sampling. They assume no cryptographic hardness and do not establish that an implemented commitment fixes the rows or produces the required challenges.

## Reproduction

Run from this directory with Bash. [env.sh](env.sh) reads the existing pinned Mathlib build. Set `CACHE_ROOT` to an equivalent Mathlib root with compiled packages if that cache moves. The checked dependency copies and oleans are present in `deps/`. To rebuild those 48 modules from the note, run `source env.sh` and then `python3 deps.py /path/to/000012-pq-zcash`. The script copies the local import closure before invoking Lean.

```bash
set -e
source env.sh
python3 benchmark.py DeterministicCore/original DeterministicCore/compressed PinGadget/original PinGadget/compressed
bash audit.sh
bash replay.sh
bash check.sh
bash check.sh compressed logs/VacuityCheck.compressed.log
cmp VacuityCheck.log logs/VacuityCheck.compressed.log
python3 validate.py
```

A rerun replaces timing records and logs. The [JSON summary](compress_summary.json) records the measurements for this audit.
