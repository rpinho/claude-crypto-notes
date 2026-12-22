# Lean 4 claim-vs-proven audit · 000139

**Verdict — the formal circuit lower bounds pass.** Lean checked all 368 modules. Kernel replay accepted all 11 public theorems, the 43 listed proof steps and the additional local theorems. The checker rejected all three deliberately invalid controls. The axiom checks found only `propext`, `Classical.choice` and `Quot.sound`. I found no verified undisclosed gap.

The headline holds for a specific language in P at **all sufficiently large lengths**. Sorting has an **infinitely often** bound. The public-key encryption application belongs to another note. The numerical estimates, average-case linear-system proposition and key-exchange remark are explicitly outside this Lean formalization.

## Scope and sources

All source citations use one-based lines. The following prefixes give the exact paths.

| Prefix | Directory |
|---|---|
| N | `<repo>/notes/000139-p-needs-superlinear-circuits` |
| L | `<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear` |
| H | `<repo>/notes/000017-index-of-encryption-and-complexity-notes` |
| S | `<repo>/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared` |

I read `N/README.md:1–56` and `N/lean/README.md:1–55`. No `SOUNDNESS.md` exists anywhere under N. I used the supplied TeX for line references to the paper. The scope is the note and its imported Lean code. The companion encryption project and independent historical or priority claims are outside this verification.

The [inventory](inventory.tsv) lists absolute paths, SHA-256 digests, line counts, imports and membership in the statement dependency graph. The three modules named at `N/lean/project.json:14–18` reach **all 184 note files** (23,571 lines) and 184 shared files (26,844 lines). I scanned each file, checked the entire build, and manually traced the public definitions, principal reductions, proof tactics and boundary cases. The [declaration index](declarations.tsv) is a lexical aid. The [exact signatures and definitions](signatures.md) are line-numbered extracts from the original source.

## What Lean proves

The primary claim at `N/README.md:5–9,56` and `N/tex/intro.tex:9–11` is an **eventual** superlinear lower bound. In the notation of `L/Statements.lean:17–18` it reads

```lean
∃ L ∈ P, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → n * Real.logb 2 n ^ c < s
```

The witness is `lookupParity`. One positive real exponent works for all sufficiently large input lengths. `superlinear_bound` is the Boolean statement. The named-language result adds bounded-error quantum circuits. The title follows by comparing the logarithmic factor with each natural constant. This also excludes arbitrary fixed real linear factors by rounding them up.

### Exact public declarations

These are all 11 entries of `N/lean/project.json:23–35`, fully qualified. Each type is a closed proposition with **zero external theorem parameters**. The last column locates the complete quantifiers in L. The display below and the [source appendix](signatures.md) together give both sides of every declaration.

| Theorem and exact type | Proof in L | Type in L |
|---|---|---|
| `Superlinear.superlinear_bound : Superlinear.SuperlinearBound` | `Main.lean:36` | `Statements.lean:17–18` |
| `Superlinear.no_linear_circuits : Superlinear.NoLinearCircuits` | `Main.lean:39` | `Statements.lean:21` |
| `Superlinear.lookupParity_is_hard : Superlinear.LookupParityIsHard` | `Main.lean:33` | `Statements.lean:24–26` |
| `Superlinear.sorting_is_hard : Superlinear.SortingIsHard` | `Main.lean:42` | `Statements.lean:30–31` |
| `Superlinear.solving_is_hard : Superlinear.SolvingIsHard` | `Main.lean:73` | `Statements.lean:35–37` |
| `Superlinear.checking_is_easy : Superlinear.CheckingIsEasy` | `LinearSystems.lean:77–93` | `Statements.lean:40–42` |
| `Superlinear.guessing_is_hard : Superlinear.GuessingIsHard` | `Main.lean:30` | `Statements.lean:55–58` |
| `Superlinear.no_cheap_data_movement : Superlinear.NoCheapDataMovement` | `DataMovement.lean:52–58` | `Statements.lean:62–64` |
| `Superlinear.channels_add_nothing : Superlinear.ChannelsAddNothing` | `Main.lean:76` | `Statements.lean:68–69` |
| `Superlinear.wires_add_nothing : Superlinear.WiresAddNothing` | `Wires.lean:29–30` | `Statements/Wires.lean:15–19` |
| `Superlinear.wired_bounds : Superlinear.WiredBounds` | `Wires.lean:68–82` | `Statements/Wires.lean:23–38` |

### Claim-by-claim comparison

| Claim and location in N | What the type and proof cover |
|---|---|
| P and the hard task, `README.md:5–13,43`, `tex/statements.tex:33–40` | `L/Definitions.lean:47–61` reads a little-endian header of length ⌊log₂(n)/2⌋. It rejects invalid widths and fits the largest possible power-of-two batch. Addresses select words, which are paired bitwise with the marking array and summed modulo two. General language inputs can repeat addresses. Permuted labels yield the hard restriction. `L/Language/PolynomialTime.lean:18–25,41–62` caps the width before exponentiation, then rejects if the cap changed it. `L/Language.lean:24–64` proves the batch fills a constant share at each large n. Lines 67–78 transfer the result to `InSize` and exclude `SIZE (fun n => C * n)`. |
| Sorting, `README.md:43`, `tex/intro.tex:17–19` | Infinitely many widths w for each fixed arity k. Sorting 2ʷ words of w bits by distinct w-bit keys requires more than w^(1+c)·2ʷ gates. The total input includes another w·2ʷ key bits. `L/Definitions.lean:63–66` and `L/Sorting.lean:27–58` use the inverse permutation as the sorting key and recover parity. The one-list theorem makes no eventual claim. |
| Guessing, `README.md:44`, `tex/statements.tex:20–31` | For every fixed natural K there is δ > 0. For each fixed k and every sufficiently large p, some powers of two p^δ ≤ d ≤ w ≤ p work simultaneously for every power-of-two t. With ≤ d^K·t·w·2ʷ gates, mean correlation is strictly below 2^(−t·2ʷ/d). Taking K = 3 gives the paper’s bound. `L/Main.lean:46–69` proves `Superlinear.sorting_and_guessing_are_hard` at common widths, with t = 1, κ ≤ w^c and threshold 2^(−2ʷ/w). |
| Solving, `README.md:45`, `tex/intro.tex:25–27` | A polynomial-time family Aₙ over F₂ has at most three ones per row and column. Given u and v with Aₙ + diag(u) invertible, even the first solution bit costs more than n(log₂ n)^c at every sufficiently large n. The input contains 2n bits. A full solution would give that bit by output selection. The sparsity bound applies to Aₙ before diagonal modification. See `L/Definitions.lean:68–75`, `L/LinearSystems/HardMatrix.lean:39,93,143–146` and `L/LinearSystems.lean:38–74`. |
| Checking, `README.md:45`, `tex/intro.tex:29` | A separate Boolean circuit for each fixed sparse A takes (u,v,x) and checks the full equation. `L/LinearSystems.lean:77–93` supplies C = 7, using row sparsity alone. This is a 7n gate upper bound, including when the matrix is singular. It does not test invertibility. |
| Signed sums, `README.md:17–33`, `tex/statements.tex:48–70` | `L/Definitions.lean:98–123` permits z guessed bits, exponent e ≤ z ≤ s and a circuit of ≤ s gates for one term. Each overhead witness selects a batch (m ≥ p for lookups, S ≥ 1 for translations) before quantifying over every integer θ ≥ 1. The uniform error is ≤ 2^(−θ·data) at size θ·κ·data. For all large multiples of 129, any **common** overhead satisfies κ > p^δ. `L/DataMovement.lean:36–58` proves a stronger disjunction over all large p, leaving which task is expensive unresolved. |
| Quantum and wired variants, `README.md:9,56`, `lean/README.md:3,48`, `tex/statements.tex:13–17` | The language, sorting and solving lower bounds apply at success ≥ 2/3 on every promised input. Guessing has its own correlation condition. For each of the first three claims the exponent precedes k, so the cutoff can depend on fixed k. Mixed channels of arity k simulate with unitaries of arity 3k at equal gate count. Wired circuits include Boolean and two-qubit channel circuits and embed into four-qubit channel circuits. `L/Wires.lean:22–30,34–64,68–82` uses unitary arity 12 to transfer all four results. The wired guessing statement selects K = 3. |

### How the principal implications close

1. **Repetition and the diagonal contradiction.** The crossing identity and savings described at `N/README.md:21–33` correspond to `L/Saving/Identity.lean:249–258`, `L/Saving/Step.lean:94–109` and `L/Saving.lean:102–128`. The universal sum in `L/Universal.lean:138–142` handles lists of fewer than 2ⁿ small sums. `L/Sums/InvariantSums.lean:22–36` specifies a short-input condition and a scale condition for halving. `L/Diagonalization.lean:53–74` meets both, bounds accumulated error by 1/4 and feeds the resulting descriptions back into the universal sum. The gap is exactly 1/2 modulo one, excluded by `L/Sums/ModOne.lean:13,52–60`. This supplies the error accounting compressed in `N/README.md:35–39`.
2. **Data movement.** `L/Halving/Stage.lean:142–146` and `L/Halving/ManyStages.lean:137–143` are conditional. `L/DataMovement.lean:36–49` splits on existence of a stage. In one branch cheap lookups imply impossible halving. In the other cheap translations imply existence of a stage. Neither cheap operation is assumed by the final theorem.
3. **Predictors.** `L/Predictors.lean:47–85,110–115` would obtain both cheap operations from predictors at every required level. The contradiction yields `Superlinear.signed_predictor_bound : Superlinear.SignedPredictorBound` and then `Superlinear.quantum_predictor_bound : Superlinear.QuantumPredictorBound` at `L/Main.lean:24,27`. For T indexing the lists, r·u = w and u ∈ {w,d}, the thresholds in `L/Predictors/Butterfly.lean:43–71` are 4^(−|T|·2ʷ) for bounded signed sums and 2^(−|T|·2ʷ) for quantum outputs. Compare `N/tex/oracles.tex:18–20` and `N/tex/quantum.tex:4–6`. The signed version explicitly requires |e(x)| ≤ 1. Both allow an arbitrary fixed power K in the size.
4. **Quantum simulation and reductions.** `L/Quantum/ToSignedSum.lean:49–59,98–106` preserves a weighted correlation over a batch with loss and requires the size parameter to cover the input length. `L/Quantum.lean:48–91,107–138` pays for that requirement, the batch and the one-digit specialization. `L/Predictors/ExactParity.lean:49–59,63–95,98–120` turns pointwise success ≥ 2/3 into correlation ≥ 1/3 and accounts for the extra gates. Solving uses the stronger multi-digit theorem with K = 7, via `L/LinearSystems/Predictor.lean:71–90` and `L/LinearSystems.lean:38–74`. An assumed solver occurs inside the contradiction.

## What is assumed and where it is disclosed

**Trust.** The Lean README states the three foundational axioms and the use of Mathlib at `N/lean/README.md:3`. The semantic review must cover the five designated modules (`N/lean/project.json:5–11`) and their shared imports. A proof that a definition has a property cannot decide whether that definition represents the intended model. The audit relies on the installed Lean kernel and the local compiled Mathlib cache. It includes no independent rebuild of Mathlib or verification with another implementation of the kernel.

**Machines and circuits.** `S/Complexity/Definitions/Classes.lean:15,31–32,44` defines P by one deterministic machine with a polynomial time budget, including an additive constant. The transition depends on finite control and scanned symbols. Outputs require halting and the specified bit list (`S/Complexity/Definitions/TuringMachine.lean:34–37,54–73`). `S/Complexity/Definitions/PolyTime.lean:20–25` measures function computation on codes. The natural dimension of Aₙ has unary encoding (`S/Complexity/Definitions/Encoding.lean:119–124`). The language input is a raw list of Boolean bits.

Boolean circuits are nonuniform, acyclic and unrestricted in depth and fan-out. The size counts gates of arity at most two with arbitrary truth tables, allowing constants and input or output wiring for free (`S/Complexity/Definitions/Circuit.lean:12–28,38–55,70–78,115`). `atLength` uses `List.ofFn` and `SIZE` uses eventual membership (`S/Complexity/Definitions/CircuitClasses.lean:19,26`). The alternative `HasCirc` accumulates gates over input bits and constants. Products concatenate their fields and finite functions supply their full tables (`S/Complexity/Definitions/Bits.lean:15–38,41–55`). `S/Complexity/Circuit/Bridge.lean:68–74` proves the exact single-output equivalence, which rules out a mismatch between these two gate counts.

**Quantum resources.** `L/Definitions.lean:22–42` quantifies one arbitrary finite advice register, pure state, unitary circuit and output selection *before* the input. Advice may depend on length and circuit, and its preparation costs no gates. The input is a basis state. The final event probabilities must agree for every input and event. `S/Quantum/Definitions/Circuits.lean:41,54–73,88–89` fixes unitary arity and placement. The note uses `C.length`, so the alternative library cost at line 102 that includes ancillas does not apply. `S/Quantum/Definitions/States.lean:42–46` gives normalization and measurement. `S/Quantum/Definitions/Mixed.lean:14–17,51–52` requires density matrices and a trace-preserving Kraus representation. `L/Definitions/Channels.lean:21–40` and `L/Quantum/Dilation.lean:157–183` handle mixed advice. `L/Definitions/Wires.lean:23–40,51–73` enforces earlier gates, single consumption of quantum wires, measurement of classical wires and unrestricted classical reuse. The model permits any fixed gate locality, with no bound here for locality growing with input length.

**Probability and oracles.** `S/Probability/Definitions.lean:19–23,33,131–137` uses finite-support real laws with nonnegative normalized weights. In `L/Definitions.lean:79–93` the labels are fixed before sampling. The permutations are uniform and independent across lists. Both Y and Z are independent uniform arrays. The absolute value is *inside* the average over permutations and *outside* the conditional expectation over data and measurements. Thus an upper bound ε on mean correlation bounds the overall absolute success advantage over 1/2 by ε/2, by the triangle inequality and the sign identity at `L/Predictors/ExactParity.lean:53–59`. This gives no pointwise guarantee for each fixed permutation or arbitrary data distribution. The intermediate oracles are signed kernels with explicit costs (`L/Oracles/Kernels.lean:3–10`, `L/Oracles/Runs.lean:45–56`). No random-oracle model, ideal signature scheme, or cryptographic hardness assumption occurs in the public propositions. The [import check](closure.log) found the three shared cryptography definition modules only under the sanity tests among the three checked roots. See `L/Sanity.lean:4` and the library comparison at `L/Quantum/SharedModel.lean:1–13`.

### Disclosures and claims outside the formal conclusions

| Claim | Audit classification |
|---|---|
| Public-key encryption that costs slightly more gates to break than to use (`N/README.md:44`, `N/tex/intro.tex:21`) | The authors attribute this application to a separate note. The local formal result is the correlation bound. No encryption construction, security game or security reduction is among the eleven exports. |
| Average-case linear systems and key exchange (`N/tex/systems.tex:39–43,127–132`) | Proposition 21.3 asserts a squared-correlation upper bound 2^(−q·log^c n). Remark 21.5 states agreement and a resource-bounded correlation bound ≤ 2^(−√n), and explicitly limits the security range. `N/lean/README.md:50–53` and `L/LinearSystems.lean:28–30` disclose these omissions and the switch to one block. The worst-case first-bit proof provides no independent verification of those claims. |
| Exponent below 10⁻¹⁴ and extreme length threshold (`N/README.md:49`, `N/tex/context.tex:16`, `N/tex/removal.tex:95–97`) | Estimates about the paper’s derivation. `N/lean/README.md:53` explicitly excludes them. Lean supplies existence of a positive exponent and eventual validity. It gives no numerical cutoff or upper bound on the optimal exponent. |
| Background and broader discussion (`N/README.md:5,9,11,27,51,55`, `N/tex/intro.tex:7,13–15`) | The counting bound for typical functions, historical records, conjecture attribution, independent matrix-multiplication route, one-pass computer description, sorting-network upper bound and whole-word switch optimality, later improvement, inspiration from 3-SAT, and discussion of proof barriers are context. The local network sanity theorem gives O(w²) gates per data bit (`L/Sanity/Networks.lean:14,39`). No P versus NP separation follows. |
| Details of the printed argument (`N/lean/README.md:44–53`) | Lean uses a counting tactic, different constants, restricted halving and a different proof of several intermediate steps. For example, `N/tex/invariant.tex:69–72` states an identity at each scale with ≤ 2ⁿ pieces, while `L/Universal.lean:138–142` gives a weighted identity with < 2ⁿ pieces. The latter suffices at `L/Diagonalization.lean:59–74`. The paper’s constant-factor saving (`N/tex/saving.tex:42–50`) also has a backwards formulation in `L/Saving/Step.lean:94–99`. These differences are consistent with the stated scope of formalization. |

## Gap and vacuity review

**No verified undisclosed mathematical gap, bug or counterexample emerged in the checked claims.** The following boundaries matter when interpreting the README.

* The relations `Sorts` and `FirstCoordinate` accept every answer for duplicate keys and singular systems respectively. At n = 0 the first coordinate has no index. These are explicit premises at `L/Definitions.lean:65–66,74–75`, matching `N/tex/intro.tex:18,26` and the asymptotic quantifier. `L/Sanity/Tasks.lean:39–48` establishes the unique required output under each promise. `L/Sanity.lean:30–67` constructs solutions for Boolean, three-qubit unitary and wired circuits. Extremely small fixed gate arities can lack a solver. The lower bounds also cover arities for which solutions provably exist.
* `L/Sanity.lean:116–126,137–152` exhibits a perfect predictor at some size and a common polynomial overhead at all positive address lengths. `L/Sanity/Tasks.lean:58–73,105–126` derives the constant guess correlation 2^(−tw·2ʷ) and excludes zero overhead for positive widths. The conjectured cheap overhead is intentionally ruled out. There are witnesses for the premises at larger overhead.
* The shared `Bits` class is general. A value-level probability statement would need care if different answers shared an encoding. The wired transfer at `L/Wires.lean:34–55` uses the stronger `Strings` property for the output type. Its instances cover bits, products and tables (`L/Gates/Strings.lean:15–23,38–53`). `L/Sanity/Channels.lean:58–79` and `L/Sanity.lean:97–111` explicitly require surjectivity for the generic decoding lemmas.
* [Probes.lean](Probes.lean) lines 8–26 verify all 16 cases of the one-bit crossing identity in `N/README.md:21–25` and a seven-bit `lookupParity` example with a variable first address. Lines 29–39 check identity keys and the two off-promise cases. Lines 43–58 prove that a nonnegative `NeedsMoreThan` forces every constant answer to fail somewhere, then extract a valid invertible input and a conflicting first coordinate. A constant answer costs zero gates, so an empty promise cannot explain the lower bound. These are new audit tests. The [Lean output](probes.log) records their axiom checks.


### Proof simplification and independent type checks

[Corollaries.lean](Corollaries.lean) lines 6–8 give a two-line derivation of `SortingIsHard` by projecting the joint conclusion at `L/Main.lean:46–69`. The latter uses `NoPredictor.sorting` and the guessing result directly, so this avoids repeating the asymptotic argument at `L/Sorting.lean:45–58` for the standalone export. It retains the full proof of the joint theorem. I found no comparable shortcut to the core predictor bound. Lines 11–24 show that the **same hard matrix family** admits an invertible diagonal choice at every sufficiently large dimension. Lines 27–29 ascribe the headline directly to the explicit real-valued inequality, fixing the parentheses and casts. See [Corollaries.log](Corollaries.log).

## Source integrity and trust checks

The source revision is `a9d52cd52f439085d5bcb306a8c318cd258878e9` ([source.log](source.log)). I copied `N/lean` and H into sibling folders under `results/build/`. The [scanner](scan.py) compares each copied Lean module byte for byte with its source, checks reachability and applies the repository’s code filters from `H/lean/check.py:27–43,106–120`. It also scans code after stripping comments and strings while retaining line numbers. [scan.log](scan.log) and [flags.tsv](flags.tsv) record the results.

| Construct in the 184 note files | Result |
|---|---|
| `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `bv_decide`, `unsafe`, compiler-trust and kernel-skip markers tested | Zero code matches. Also zero for these markers in the shared import closure. |
| `#print axioms` | Zero instances in the note. The audit adds [Audit.lean](Audit.lean) with one query for each of the 11 named results and all 43 configured steps. |
| `partial def` | Ten occurrences in `L/Gates/Tactic.lean:45,81,96,104,125,150,156,173,185,225`. These are expression and proof search helpers. Lines 235–258 construct a `HasCirc.mono` proof and leave the gate count comparison and side conditions as goals. The shared imports contain 31 further `partial` occurrences in tactic and metaprogramming files, itemized in [flags.tsv](flags.tsv). |
| Syntax and evaluation | `L/Gates/Rules.lean:14–25` defines `lengths` and `gates`. `L/Halving/Powers.lean:17–21` expands exponent comparisons to lemmas and `omega`. `L/Sanity/Tasks.lean:31,34` uses `decide +kernel`. The word “opaque” in the metaprogramming name `mkFreshExprSyntheticOpaqueMVar` at `L/Gates/Tactic.lean:255` refers to a metavariable for an outstanding obligation. |

The [warning log](warnings.log) contains six local uses of the deprecated lemma `mul_le_one₀` at `L/Levels/Flatten.lean:162,179`, `L/Levels/Layers.lean:58`, `L/Levels/SignedMeasure.lean:151`, `L/Oracles/Compaction.lean:62` and `L/Oracles/Selection.lean:64`. The shared modules add four deprecation warnings and one missing docstring. These are maintenance issues. All affected modules typechecked.

### Reproduction and environment

The initial `lake build Superlinear` in the copy of H encountered a DNS failure ([lake.log](lake.log)). The local Lake file points at H (`N/lean/lakefile.toml:1–6`), which supplies the Mathlib revision and target (`H/lakefile.toml:10–13,644–646`). I recovered 8,908 archives tagged `d13f23b723b8a846827a245b89c10fc7d3f11612` from the local Lean cache using [select_archives.py](select_archives.py) and Lean’s `leantar`. See [cache.log](cache.log) and [extract.log](extract.log). The retained Mathlib tree occupies about 6.8 GiB and the working project copies with compiled modules about 235 MiB. The evidence ZIP excludes both trees. The successful compilation route uses the repository’s `build.py` invoking Lean directly with strict implicit arguments, per `H/lean/build.py:23–28,184–207`.

The shared instructions target Linux (`H/lean/README.md:80–101`). On this macOS host [launch.py](launch.py) preserves the existing stack limit when raising it at `H/lean/build.py:34–35` raises `ValueError`. [recheck.py](recheck.py) precompiles the isolated statement closure in a new directory, reuses that directory through the checker’s freshness checks and retains it after replay in place of cleanup at `H/lean/check.py:124–131`. The copied Lean sources, checker source, proof criteria and negative controls are unchanged. The checker’s `addDeclWithoutChecking` at `H/lean/tools/Replay.lean:180` accompanies a kernel check in a separate task on the preceding environment (lines 177–181). Replay waits for every such task and propagates errors at lines 199–202. Lines 295–325 and 347–356 implement the negative tests, statement checks, extra theorem replay and axiom check.

These commands summarize the run with `OUTDIR` pointing at this report’s directory and `SRC` at N. The cache extraction and prepare steps describe the first run. The retained artifacts allow rerunning the Lean probes directly.

```sh
cd "$OUTDIR"
python3 select_archives.py > archives.txt
mkdir -p mathlib
cd build/000017-index-of-encryption-and-complexity-notes
lean --version
lake --version
lake build Superlinear
"$(lean --print-prefix)/bin/leantar" -C "$OUTDIR/mathlib" --jobs 4 -x - < "$OUTDIR/archives.txt"
cd lean
export MATHLIB="$OUTDIR/mathlib"
python3 "$OUTDIR/launch.py" "$OUTDIR/graph.py" > "$OUTDIR/graph.log"
python3 "$OUTDIR/launch.py" "$OUTDIR/scan.py" "$SRC"
JOBS=6 python3 "$OUTDIR/launch.py" build.py p-needs-superlinear-circuits
JOBS=2 python3 "$OUTDIR/launch.py" "$OUTDIR/recheck.py" prepare
JOBS=3 python3 "$OUTDIR/launch.py" "$OUTDIR/recheck.py" verify
zsh "$OUTDIR/test.zsh" Audit
zsh "$OUTDIR/test.zsh" Probes
zsh "$OUTDIR/test.zsh" Corollaries
```


### Selected command outputs

The environment and initial Lake attempt appear in [lake.log](lake.log). The direct Lean build and isolated recompilation appear in [build.log](build.log) and [prepare.log](prepare.log).

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
lake exit=1
Keeping existing resource limit 3 (8372224, 67092480) current limit exceeds maximum limit
built 368 of 368 modules
build exit=0
built 19 of 19 modules
TRUSTED 5 files, 353 lines
LIBRARY 14 files, 1375 lines
prepare exit=0
```

The [replay log](replay.log) includes all 43 `PROOF-ONLY` entries. These check proof validity and axioms for intermediate lemmas. The 11 `PASS` entries additionally check correspondence to the named propositions. Counts of replayed declarations are incremental.

```text
CONTROL the wrong proof was rejected
CONTROL the theorem restated as True was rejected
CONTROL the ill-typed definition was rejected
PASS Superlinear.superlinear_bound : Superlinear.SuperlinearBound (5965 declarations replayed)
PASS Superlinear.no_linear_circuits : Superlinear.NoLinearCircuits (4 declarations replayed)
PASS Superlinear.lookupParity_is_hard : Superlinear.LookupParityIsHard (0 declarations replayed)
PASS Superlinear.sorting_is_hard : Superlinear.SortingIsHard (9 declarations replayed)
PASS Superlinear.solving_is_hard : Superlinear.SolvingIsHard (649 declarations replayed)
PASS Superlinear.checking_is_easy : Superlinear.CheckingIsEasy (7 declarations replayed)
PASS Superlinear.guessing_is_hard : Superlinear.GuessingIsHard (0 declarations replayed)
PASS Superlinear.no_cheap_data_movement : Superlinear.NoCheapDataMovement (0 declarations replayed)
PASS Superlinear.channels_add_nothing : Superlinear.ChannelsAddNothing (103 declarations replayed)
PASS Superlinear.wires_add_nothing : Superlinear.WiresAddNothing (248 declarations replayed)
PASS Superlinear.wired_bounds : Superlinear.WiredBounds (31 declarations replayed)
AXIOMS propext Classical.choice Quot.sound
DONE bad=0
GROUP main 40400c2c80a52a7f passed
check exit=0
```

The [complete Lean transcript](Audit.log) gives all 54 `#check` and `#print axioms` results and the pretty-printed statement definitions. The first 11 queries cover the public exports.

```text
Superlinear.superlinear_bound : Superlinear.SuperlinearBound
'Superlinear.superlinear_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.no_linear_circuits : Superlinear.NoLinearCircuits
'Superlinear.no_linear_circuits' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.lookupParity_is_hard : Superlinear.LookupParityIsHard
'Superlinear.lookupParity_is_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.sorting_is_hard : Superlinear.SortingIsHard
'Superlinear.sorting_is_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.solving_is_hard : Superlinear.SolvingIsHard
'Superlinear.solving_is_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.checking_is_easy : Superlinear.CheckingIsEasy
'Superlinear.checking_is_easy' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.guessing_is_hard : Superlinear.GuessingIsHard
'Superlinear.guessing_is_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.no_cheap_data_movement : Superlinear.NoCheapDataMovement
'Superlinear.no_cheap_data_movement' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.channels_add_nothing : Superlinear.ChannelsAddNothing
'Superlinear.channels_add_nothing' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.wires_add_nothing : Superlinear.WiresAddNothing
'Superlinear.wires_add_nothing' depends on axioms: [propext, Classical.choice, Quot.sound]
Superlinear.wired_bounds : Superlinear.WiredBounds
'Superlinear.wired_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]

lean exit=0
```

The two audit-specific files produced the following output.

```text
'Audit.crossing' does not depend on any axioms
'Audit.lookupTest' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.sortIdentity' depends on axioms: [Quot.sound]
'Audit.duplicateKeys' does not depend on any axioms
'Audit.singular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.constantFails' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.actualInstance' depends on axioms: [propext, Classical.choice, Quot.sound]
lean exit=0
'Audit.sortingShort' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.hardFamilyHasValidInputs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
lean exit=0
```

## Appendix · exact public hypotheses

The following excerpts preserve the line numbers from the two statement modules. The [full appendix](signatures.md) includes the definitions behind the predicates, the inline joint theorem, the channel specialization and the two stronger predictor bounds.

### `<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean`

```lean
 11  noncomputable section
 12  namespace Superlinear
 13  open Complexity Filter Matrix
 14  
 15  /-- **The theorem of the front page.** For some `c > 0`, a language in P needs more than n (log n)ᶜ gates at all large
 16  lengths. -/
 17  def SuperlinearBound : Prop :=
 18    ∃ L ∈ P, ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, InSize .binary (atLength L n) s → n * Real.logb 2 n ^ c < s
 19  
 20  /-- **The title.** Kolmogorov's conjecture is false: some language in P has no circuits of linear size. -/
 21  def NoLinearCircuits : Prop := ∃ L ∈ P, ∀ C : ℕ, L ∉ SIZE fun n => C * n
 22  
 23  /-- **Theorem 1.1**, with its language. The bound also holds for quantum circuits. -/
 24  def LookupParityIsHard : Prop :=
 25    lookupParity ∈ P ∧ ∃ c > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in atTop,
 26      NeedsMoreThan k (fun x answer => answer = atLength lookupParity n x) (n * Real.logb 2 n ^ c)
 27  
 28  /-- **Theorem 1.2.** For infinitely many `w`, sorting `2 ^ w` words of `w` bits by distinct keys needs more than wᶜ
 29  gates for each bit of the words. -/
 30  def SortingIsHard : Prop :=
 31    ∃ c > (0 : ℝ), ∀ k, ∃ᶠ w : ℕ in atTop, NeedsMoreThan k (Sorts w) ((w : ℝ) ^ (1 + c) * 2 ^ w)
 32  
 33  /-- **Theorem 1.3.** For some explicit sparse matrices, one coordinate of the solution needs more than n (log n)ᶜ
 34  gates. -/
 35  def SolvingIsHard : Prop :=
 36    ∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) F2, PolyTime A ∧ (∀ n, Sparse (A n)) ∧
 37      ∃ c > (0 : ℝ), ∀ k, ∀ᶠ n : ℕ in atTop, NeedsMoreThan k (FirstCoordinate (A n)) (n * Real.logb 2 n ^ c)
 38  
 39  /-- A proposed solution of such a system can be checked with a linear number of gates. -/
 40  def CheckingIsEasy : Prop :=
 41    ∃ C : ℕ, ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) F2), Sparse A →
 42      HasCirc (fun ((u, v, x) : Word n × Word n × Word n) => decide ((A + diagonal u) *ᵥ x = v)) (C * n)
 43  
 44  /-- No Boolean or quantum circuit with `κ` gates for each bit of `Y` guesses the parity of `t` permuted lists with a
 45  mean correlation of `ε` or more, whichever fixed labels are permuted to show it `π`. -/
 46  structure NoPredictor (k t w κ : ℕ) (ε : ℝ) : Prop where
 47    boolean : ∀ (labels : Lists t w (2 * w)) (guess : _ → F2), HasCirc guess (κ * (t * w * 2 ^ w)) →
 48      meanCorrelation labels (fun x => bitSign (guess x)) < ε
 49    quantum : ∀ (labels : Lists t w (2 * w)) (guess : _ → Law F2), HasQuantumCirc k guess (κ * (t * w * 2 ^ w)) →
 50      meanCorrelation labels (fun x => (guess x).ex bitSign) < ε
 51  
 52  /-- **Theorem 7.4: even guessing is hard.** Below every large `p` there is a word length `w` at which `d ^ K` gates for
 53  each bit are not enough even for a correlation that halves with every `d` words. Here `d` is at least a fixed power of
 54  `p`. The paper has `K = 3`. -/
 55  def GuessingIsHard : Prop :=
 56    ∀ K : ℕ, ∃ δ > (0 : ℝ), ∀ k, ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ,
 57      d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧
 58      ∀ t : ℕ, t.isPowerOfTwo → NoPredictor k t w (d ^ K) (2 ^ (-(t * 2 ^ w / d) : ℝ))
 59  
 60  /-- **Theorem 7.8: signed sums cannot move data cheaply.** If the address length is a large multiple of 129, look-ups or
 61  translations have an overhead of more than a fixed power of it. -/
 62  def NoCheapDataMovement : Prop :=
 63    ∃ δ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, 129 ∣ p →
 64      ∀ κ : ℕ, LookupsHaveOverhead p κ → TranslationsHaveOverhead p κ → (p : ℝ) ^ δ < κ
 65  
 66  /-- A circuit of channels with mixed advice is a circuit of equally many unitaries with pure advice, each on three times
 67  as many qubits. The bounds above hold for every `k`, so they hold for circuits of channels too. -/
 68  def ChannelsAddNothing : Prop :=
 69    ∀ (α β : Type) [Bits α] [Bits β] (k s : ℕ) (f : α → Law β), HasChannelCirc k f s → HasQuantumCirc (3 * k) f s
 70  
 71  end Superlinear
```

### `<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements/Wires.lean`

```lean
 11  open Complexity Filter
 12  
 13  /-- Gate for gate, the circuits of Definition 7.2 can do all that Boolean circuits and channels on two qubits can do,
 14  and nothing that channels on four qubits cannot. -/
 15  def WiresAddNothing : Prop :=
 16    ∀ (α β : Type) [Bits α] [Bits β] (s : ℕ),
 17      (∀ f : α → β, HasCirc f s → HasWiredCirc (fun x => .pure (f x)) s) ∧
 18      (∀ f : α → Law β, HasChannelCirc 2 f s → HasWiredCirc f s) ∧
 19      (∀ f : α → Law β, HasWiredCirc f s → HasChannelCirc 4 f s)
 20  
 21  /-- The four lower bounds for the quantum circuits of Definition 7.2. A circuit has an input wire for each bit of the
 22  task's input, and an output wire for each bit of the answer. -/
 23  def WiredBounds : Prop :=
 24    -- Theorem 1.1
 25    (lookupParity ∈ P ∧ ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : WiredCircuit _ _,
 26      C.Solves (fun x answer => answer = atLength lookupParity n x) → n * Real.logb 2 n ^ c < C.size) ∧
 27    -- Theorem 1.2
 28    (∃ c > (0 : ℝ), ∃ᶠ w : ℕ in atTop, ∀ C : WiredCircuit _ _,
 29      C.Solves (Sorts w) → (w : ℝ) ^ (1 + c) * 2 ^ w < C.size) ∧
 30    -- Theorem 1.3
 31    (∃ A : ∀ n : ℕ, Matrix (Fin n) (Fin n) F2, PolyTime A ∧ (∀ n, Sparse (A n)) ∧
 32      ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ C : WiredCircuit _ _,
 33        C.Solves (FirstCoordinate (A n)) → n * Real.logb 2 n ^ c < C.size) ∧
 34    -- Theorem 7.4
 35    (∃ δ > (0 : ℝ), ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ,
 36      d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧
 37      ∀ t : ℕ, t.isPowerOfTwo → ∀ (labels : Lists t w (2 * w)) (C : WiredCircuit _ _),
 38        C.size ≤ d ^ 3 * (t * w * 2 ^ w) → meanCorrelation labels C.bias < 2 ^ (-(t * 2 ^ w / d) : ℝ))
 39  
 40  end Superlinear
```
