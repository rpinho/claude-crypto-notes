# Lean 4 claim-vs-proven audit · 000140

**Verdict — The core results pass.** I rebuilt all 62 Lean files and their 59 local dependencies. All 29 exported theorems passed the repository's kernel replay and matched the propositions listed in the note. All 48 additional checks passed as proof-only checks. Independent `#print axioms` queries for all 77 names returned exactly `propext`, `Classical.choice` and `Quot.sound`. No counterexample to a formal theorem emerged.

**One verified qualification concerns the meaning of probability.** The general measure version of Proposition 9.3 can return positive outer measure for a nonmeasurable set. I verified this with Lean, and separately proved the paper's support-based result for Borel probability measures on the function space. The Aaronson–Ambainis conjecture, simulation bound, finite-support compatibility result and Boolean Fourier formulation are unaffected.

## Scope and source locations

| Reference in this report | Absolute location |
|---|---|
| Note, including `README.md`, `lean/`, `tex/` and `code/` | `<repo>/notes/000140-aaronson-ambainis-proof/` |
| Unprefixed Lean filenames and subdirectories | `<repo>/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/` |
| Shared library and checker, prefixed below by `Index/` | `<repo>/notes/000017-index-of-encryption-and-complexity-notes/lean/` |
| Logs, scripts and `probe/` | `<audit_root>/megaswarm/000140-aaronson-ambainis-proof/results/` |

The repository revision was `a9d52cd52f439085d5bcb306a8c318cd258878e9`. The note has **no SOUNDNESS.md**. I used the disclosures in `lean/README.md:57–67`, `tex/formal.tex:3–5`, the theorem statements, and the definitions. Paper line references use the supplied TeX source in the order specified by `tex/main.tex:9–26`. [Inventory](inventory.tsv) records absolute paths, line counts, SHA-256, scan hits and declaration locations. [Exact signatures](signatures.md) also appear at the end of this report.

## Verified qualification — positive outer measure

**Where the wording goes beyond the type.** `lean/README.md:62` and `Statements/DisjointSupports.lean:94–95` describe positive probability for random polynomials. Lines 96–104 quantify over arbitrary maps `f : S → Ω → ℂ` and `g : T → Ω → ℂ`. Only the coordinate influences must be integrable. Neither measurability of the evaluations nor measurability of their nonzero sets is required. The conclusion literally reads

```lean
∃ x, 0 < F {s | f s x ≠ 0} ∧ 0 < G {t | g t x ≠ 0}
```

Lean permits applying a measure to any set. On a nonmeasurable set this gives its outer measure. The proof uses null sets and a finite intersection of almost-everywhere statements (`Compatibility.lean:77–88,103–111`). Those steps remain valid. The README discloses integrability, but leaves this outer-measure distinction unstated.

**Checked counterexample to the measurable-event reading.** Take one uniform coordinate with 26 possible values and degree bound 1. Equip a separate 26-element seed space with the trivial σ-algebra and a probability measure. For each seed s, set fₛ(x) to zero when x=s and to 1+i/5 otherwise. Use the same family on each side.

* Every member depends on one coordinate. Its squared norm averages to (25/26)(26/25)=1. Its sole influence is 1/26, constant in the seed and below 1/15.
* At every x the nonzero set omits exactly one seed. Neither it nor its complement is measurable. Both have outer measure 1. No x gives even one measurable nonzero event.
* [Seed.lean](probe/Seed.lean) lines 9–17 and 27–60 prove the finite calculations and the two outer measures. [MeasureProbe.lean](probe/MeasureProbe.lean) lines 19–46 prove the actual unit and influence hypotheses, lines 48–50 apply the original theorem, and lines 52–53 prove there is no measurable witness. [Lean output](measure.log) confirms all three declarations passed.

**Impact and remedy.** The example excludes an inference of event measurability from integrable influences alone. For genuinely measurable random polynomials the usual probability interpretation holds. The minimal clarification is to say “positive outer measure” or to assume measurable nonzero events for every x. Measurable evaluations suffice. This is a documentation and modeling qualification, with no contradiction to the proved statement.

**Check against the paper itself.** `tex/supports.tex:62–64` asks for members of the two supports. The finite-law and Boolean Fourier exports expressly return such members. For arbitrary Borel probability measures on the full finite-product function space, [Support.lean](probe/Support.lean) lines 10–37 supplies an additional proof, `Audit.supportCompatibility`. It assumes unit degree-bounded functions on the supports and the paper's mean influence bounds. Continuity and the unit norm imply integrability. The existing disjoint-support inequality and averaging lemmas finish the proof. This audit addition [typechecked](support.log) without adding axioms. It is separate from the note's 29 exports.

## What the note genuinely proves

All theorem names below have prefix `AaronsonAmbainis.`. The appendix reproduces the exact source types and all binders for the 29 exports. [The complete Lean transcript](axioms.log) includes the elaborated types of the 48 other checks.

### Decision queries and influential bits

| Claim and source | Verified statement and proof |
|---|---|
| Approximate the acceptance probability to 1% on at least 99% of uniform strings using O(T⁵) classical queries. `README.md:5–9`, `tex/intro.tex:11–13,24` | `simulation_theorem` in `Simulation.lean:42–58` uses C = 2²⁶(4/log 2)³. For T≥1, 0<ε≤1 and 0<δ≤1/2, one deterministic real-valued tree has depth ≤ C T⁵ log³(1/δ)/ε³. Failure means absolute error strictly greater than ε. [Audit.onePercent](probe/Specializations.lean) lines 7–14 checks ε=δ=1/100 with the constant outside all algorithm and input-size quantifiers. |
| Acceptance lies in [0,1] and has degree ≤2T. `README.md:9`, `tex/intro.tex:15` | `Basics/QuantumQueries.lean:15–33` proves unitarity, degree-one oracle dependence, `degree_acceptance` and `acceptance_mem`. The bridge to real polynomials on bits is `Sanity/Algorithms.lean:16–19`. |
| A bounded degree-d function with variance V>0 has an influential bit. `README.md:9,17`, `tex/intro.tex:19–22` | `influential_variable` at `InfluentialVariable.lean:84–95` gives the **same bit** mean square change ≥ V³/(2²¹d⁸) and mean absolute change ≥ V^(3/2)/(1350d⁴). `influential_coordinate` at lines 60–69 uses a redraw, with denominators 2²³ and 2700. Lines 75–81 account for the factor 1/2 in the bit redraw. |
| Original polynomial formulation. `lean/README.md:3–13`, `tex/formal.tex:3` | `Statements/Conjecture.lean:1,15–23` imports only Mathlib. `aaronson_ambainis_conjecture` at `InfluentialVariable.lean:118–134` chooses **C=14**. For 0<ε≤V, V≤1/4 gives ε¹¹≤2⁻²²≤2⁻²¹. With d≥1 this absorbs the constant. Lines 99–115 transport the uniform average and flip exactly. |

### Why the query bound follows

1. **Weights.** `README.md:13–17` and `tex/certificates.tex:10–20` correspond to `IsCertificate` in `Definitions/ProductSpaces.lean:76–90`. Every pair x,z is covered, including simultaneous changes. `Certificates.lean:55–75` combines upper and lower changes using a proved duality bound, giving size π²d²/2. For quantum acceptance this is ≤2π²T². The simulation uses the convenient upper bound 20T² at `Simulation/ProductSpaces.lean:72–76`.
2. **Boundary and shortcuts.** `README.md:21–35`, `tex/boundary.tex:63–70`, `tex/determinant.tex:6–10`. The partner in the formal cube lemma is the antipode. Each s has its own Q(s). At cost strictly below κ(s), flips inside Q preserve membership and flips outside Q keep the antipode out. The conclusion bounds the sum of κ by the weighted outgoing edge count. `Determinant.lean:19–33` proves this for nonnegative costs using a minimal monomial, column operations and an edge bound. Lean even drops κ≥0. Lines 37–50 give the distance case. The README's independent input pairs enter through hybrids in `Concentration/OneLevel.lean:42–60,79–147`. The proof uses a probability estimate for good pairs, with no universal disjointness assumption about heavy bits.
3. **Concentration.** `tex/variance.tex:4–10,18–28,56–58`. `Concentration/Setting.lean:70–88` encodes the two weight systems and half-mass condition. `FallsAndRises.one_level_strict` at `Concentration/OneLevel.lean:159–168` has factor 16L/τ. `Concentration/Variance.lean:47–96` proves V^(3/2) ≤ 108L Σᵢ E[Wᵢ] E|Δᵢf| ≤ 108L²ξ when each expected weight is ≤ξ. Here Δᵢ means a redraw difference. This controls a distribution, allowing outliers. `Concentration/Tails.lean:71–103` proves failure ≤2/2ᵏ about a median for k≥1, with thresholds ε³/(2¹⁰k²L²) or ε⁶/(2¹³k²L²) for absolute or squared change respectively (`tex/simulation.tex:21–28`).
4. **Stopping.** `Simulation/Greedy.lean:38–47,68–80,98–108` chooses an unread coordinate of conditional expected weight >ξ and decreases the number of free coordinates. Expected queries are ≤L/ξ, and the probability of at least k⌈2L/ξ⌉ queries is ≤2⁻ᵏ. `Simulation/Approximation.lean:48–86` uses the conditional mean for mean square loss, or a median and truncation for bounded depth. The two failure terms add to 3/2ᵏ. See `tex/simulation.tex:43–54`.
5. **Exponent five.** Merely substituting d=2T into the polynomial theorem gives degree-six scaling. The extra ingredient is `spectral_sensitivity_acceptance` at `Simulation/Hybrid.lean:85–94`, which bounds the reweighted sum by 2T E[G²] for every nonnegative G (`tex/simulation.tex:59–62`). `Simulation/Moments.lean:111–142` and `Simulation/ProductSpaces.lean:61–98` use this for restricted functions. The final coefficient before rounding is 58,982,400 plus a separate additive k at lines 94–98.

For Theorem 7.1, `tex/simulation.tex:4–11` matches `Statements/ProductSpaces.lean:73–94`. The first bound is on the expected number of queries with mean squared error ≤ε. The second bounds the maximum number with error >ε on probability ≤3/2ᵏ.

| Input, with 0<ε≤1 and k≥1 | Expected queries | Maximum queries |
|---|---|---|
| [0,1]-valued polynomial, d≥1 | 2¹⁴d⁶/ε^(3/2) | 2¹⁸d⁶k³/ε³ |
| Quantum acceptance, T≥1 | 2¹⁷T⁵/ε^(3/2) | 2²⁶T⁵k³/ε³ |

`simulation_on_product_spaces` sets k=⌈log₂(3/δ)⌉ for 0<δ≤1 (`Simulation/ProductSpaces.lean:101–108`, `tex/simulation.tex:13–15`). `random_oracle_simulation` at `Simulation.lean:61–66` gives a bounded-output classical query algorithm for a uniform random function with finite domain and finite additive commutative group codomain. Its query budget is the natural-number floor of the same depth bound.

### Disjoint supports, compatibility and examples

* `tex/intro.tex:28`, `tex/supports.tex:3–16` and `Statements/DisjointSupports.lean:19–60` require one-sided disjointness aₖ(x)=0 or bⱼ(x)=0 whenever k<j. Both functions of an active index must be nonzero somewhere on the leaf, possibly at different points. The tree returns the unique active index if one exists. `DisjointSupports.lean:75–119` proves depth ≤π²A²B/2, or strictly fewer than π²A²B queries in fewer than 2B rounds for positive A,B. A union of subcubes of codimension ≤A on the first side yields AB queries and B rounds. The two-function version identifies a vanishing member on every input.
* `tex/supports.tex:47–54` and `RationalDegree.lean:15–39` give D(f)≤⌊π²A²B/2⌋ from exact nonzero-set representatives, and D(f)≤5d³ for a ratio p/q of degree bounds d with q nowhere zero. The intermediate lemma `nondeterministic_le_rational` uses p and q−p. Taking minimal degrees gives the paper's corollary. `Sharpness/Grid.lean:88–94` constructs a function needing at least d² queries.
* `README.md:39`, `tex/supports.tex:58–71` and `Compatibility.lean:96–119` give compatibility at d≥1 and every expected influence ≤1/(15d⁴). A fixed pair is the point-mass case. Unit norm means E‖f‖²=1. Compatibility uses the squared difference from the coordinate mean, **one quarter** of the bit-flip influence on uniform real bits. `Compatibility/Fourier.lean:27–78` proves the Fourier identity, recovers degree and proves integrability. The support witnesses in the Fourier version are for the two-element group, as disclosed at `lean/README.md:62`.
* `Compatibility/Revealment.lean:10,17–20,76–94` treats real functions for Lemma 9.4. The paper states an inner-product-space lemma. The use for complex values is justified by splitting real and imaginary parts in `Compatibility/Influences.lean:19–29,62–67`. The broader standalone lemma is outside the formal statement, explicitly disclosed at `lean/README.md:63`.
* `tex/supports.tex:85–89` and `Sharpness/Incompatible.lean:120–143` show the larger threshold 80(log₂ d/d)² can fail for every d≥2 and every nontrivial finite uniform alphabet. This is a pair of laws with bounded **expected** influences. It does not establish optimality of exponent four.

### Protocol results and their scope

`tex/agreement.tex:9–18,43–45` and `Statements/KeyAgreement.lean:20–64` describe idealized, finite-dimensional, information-theoretic statements. The theorem signatures in the appendix give the exact constants. `KeyAgreement.lean:74,92,101,112` contains the four exports. Their types match the classical-transcript cubic query bound, the fewer-than-2qB rounds variant, the classical-Alice variant, and the final quantum message variant. The latter additionally preserves each original transcript/key mass. These results concern the specified abstract protocol model. No concrete deployed scheme, efficient implementation or computational-security reduction was checked.

The condition for Theorem 10.1 is **zero probability of different non-abort outputs for every oracle**. `Protocol.KeyIsFoundBy` only quantifies over positive-probability executions with two actual keys. Theorem 10.3 has a separate equality condition for all output labels under the identity channel. It does not import the abort exception from 10.1. The quantified classical query and round bounds apply to all transcripts and oracles. Parts (a) and (b) take positive budgets. Part (c) and 10.3 also allow zero budgets.

## What is assumed and how it is disclosed

| Model or premise | Evidence and judgment |
|---|---|
| Finite, independent coordinates | `Definitions/ProductSpaces.lean:19–45` sets the law to the product of finite marginals. The `Law` interface requires a normalized nonnegative finite average (`Index/shared/Shared/Probability/Definitions.lean:17–23,33–45,66,108,135`). `tex/certificates.tex:6–8` assumes full support. Lean allows zero masses, disclosed in `lean/README.md:59`. The result gives no general guarantee for correlated inputs such as permutations (`tex/intro.tex:24`). |
| Degree and boundedness | Degree is a sum of functions each reading at most d coordinates (`Definitions/ProductSpaces.lean:53–54`, `Index/shared/Shared/Quantum/Definitions/Degree.lean:11–18`). For bits, `Index/shared/Shared/Algebra/MvPolynomial/Defs.lean:14–26` requires an actual polynomial representative. The range constraint holds on the whole cube. V>0 excludes constant functions and the empty-coordinate case. Both are explicit at `Statements/Introduction.lean:51–54`. |
| Query model | `Definitions/ProductSpaces.lean:132–147` requires a coordinate-controlled unitary. `Index/shared/Shared/Quantum/Definitions/Queries.lean:21,28,47–76` specifies finite workspace, normalized fixed start, fixed query count, unitary steps and final measurement with Boolean postprocessing. `Simulation.lean:21–39` identifies phase and additive oracle actions. The single-algorithm statement does not separately prove a reduction from every circuit formalism with intermediate measurements. Finite dimension is disclosed at `lean/README.md:59`. |
| Deterministic tree and cost | `Definitions/ProductSpaces.lean:96–126` counts the size of each read set, one round per read node, and bounds all realized paths. Repeated reads are charged again. The syntax permits repeats, while the paper describes distinct coordinates. The greedy construction removes each chosen coordinate. `Basics/Uniform.lean:34–76` supplies sequentialization and the Boolean decision-tree conversion. See also `Index/shared/Shared/Complexity/Definitions/DecisionTree.lean:18–35` and `Index/shared/Shared/Cryptography/Definitions/Queries.lean:18–40`. |
| Computation between queries | Costs exclude runtime, memory, precision and constructing the tree. The tree may depend on the algorithm and the distribution. The greedy choice uses `h.choose` (`Simulation/Greedy.lean:43–47`). The result is existential and permits real leaf labels. This scope is explicit at `README.md:7` and `tex/intro.tex:24`. |
| Random oracle and prior information | `Statements/Introduction.lean:31–37` draws the whole function uniformly. A is quantified before this draw. The note supplies no standalone theorem about correlated auxiliary input, permutations, computational hardness, signature security or a concrete cipher. `README.md:42` and `tex/intro.tex:26` refer to companion notes for other applications. |
| Protocol independence and communication | `Definitions/Protocols.lean:23–47,70–86,106–133` uses finite workspaces and message alphabet, oracle-independent local density matrices in a tensor product and an inductive conversation. Shared initial entanglement or correlated private states are outside this type. Adaptive speakers generalize the fixed order of `tex/agreement.tex:9–10`. Both sides may use local measurements. A classical query measures the position first. See `lean/README.md:59–60`. |
| Protocol budgets and final message | Counters advance on queries, and budgets are checked on positive-mass counted outcomes (`Definitions/Protocols.lean:49–62,88–99,135–142,178–184`). `KeyAgreement/Counting.lean:249–301` relates counted outcomes to actual executions and circuit bounds. The last message has a finite channel and Alice has a transcript-dependent, oracle-independent POVM. Bob may still query (`Definitions/Protocols.lean:148–176`, `Index/shared/Shared/Quantum/Definitions/Mixed.lean:40–58`). These choices and the stronger preservation property are disclosed at `lean/README.md:60`. |

### Nonvacuity and boundaries

* `Sanity/Algorithms.lean:22–29,31–47` supplies a degree-one bit of variance 1/4 and an unbounded family defeating removal of the range assumption. Lines 70–96 exhibit a one-query Deutsch algorithm and force depth at least two when both errors are below 1/2. The T≥1 hypothesis is printed in Theorem 1.1. A zero-query fixed-start algorithm has input-independent acceptance by the state definition.
* `Sanity/Separating.lean:18–33` exhibits the hypotheses and forces a query. `Sanity/Compatibility.lean:36–47,61–68` provides a unit example with zeros and disjoint indicators if the influence threshold is relaxed to 1/2.
* An always-aborting protocol vacuously satisfies the non-abort recovery clause. This follows directly from `Statements/KeyAgreement.lean:18–25` and is explicitly allowed by `tex/agreement.tex:10–12`. The theorem has substantial nonvacuous instances. `Sanity/ProtocolExamples.lean:145–159,181–186,279–287,323–340` checks positive examples and a failed agreement premise. `Sanity/ProtocolProbabilities.lean:114–155` proves normalization. `Sanity/Superposition.lean:45–48` checks that removing the classical-query restriction changes the result. The negligible-error question remains open in the note at `tex/agreement.tex:29–32`.
* The paper's other examples and citations are separate from the 29 exports. `README.md:5–9,13–15,35,39,42` attributes historical results, prior bounds and search separations, mentions independent discovery and refers to other notes. The comparator O(T⁶) at fixed errors and the different logarithmic dependence are discussed at `tex/intro.tex:17,26`. This audit checks the supplied claims against Lean, without adjudicating priority, the literature or the companion notes.
* The Grover, Chebyshev and biased OR-of-AND examples and proposed sharper bounds at `tex/context.tex:7–17`, the single-message time-lock interpretation at `tex/agreement.tex:27`, the cited commitment implication at line 36 and the swap-test illustration at line 40 have no separate checked exports. `lean/README.md:65` and `tex/formal.tex:5` disclose these limits. The PDF's theorem numbering is represented here by its TeX sources.

## Trust and verification record

**Coverage.** `lean/project.json:5–21,22–51,53–101` declares the statement and definition modules, 29 main names and 48 steps. `Main.lean:1–13` reaches every local Lean file transitively. I scanned the full text of each note file, reviewed its declarations and traced the statement definitions, proof dependencies and sanity checks. The [scan results](scan.log) record 6,456 lines and zero raw matches in the 62 files for the checked markers, including `#print axioms`, `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `partial`, `unsafe`, `bv_decide`, custom elaborators and kernel-bypass options. The axiom commands were added only to the audit probe.

In the 59 imported shared files the six `partial` hits describe partial families or partial traces in comments (`Index/shared/Shared/LinearAlgebra/Orthonormal.lean:6,51`, `Index/shared/Shared/Quantum/Definitions/Mixed.lean:18,21`, `Index/shared/Shared/Quantum/Mixed/PartialTrace.lean:92,108`). The differentiation tactic macros and goal guard at `Index/shared/Shared/LinearAlgebra/Derivative.lean:73–89` and positivity command at `Index/shared/Shared/LinearAlgebra/Positivity.lean:28–36` operate at elaboration time. The proof terms passed kernel replay.

**Verification boundary.** The checker rebuilds the statement environment separately and compares each main proof's type with an approved proposition. `PROOF-ONLY` means that an auxiliary lemma's proof is checked without requiring its type to be a named proposition in a statement module. `Index/check.py:106–163` and `Index/tools/Replay.lean:24,139–140,163–199,318–356` describe the checks. The checker is external software and itself uses unsafe Lean code to read declarations. It is outside the theorem imports. Lean, its kernel, the locally compiled Mathlib dependency tree and the host remain trusted infrastructure. I checked the package revisions and used the existing dependency binaries. I did not bootstrap Lean or rebuild Mathlib.

**Build conditions.** `lean/lakefile.toml:1–6` refers to the shared project. An isolated `lake -f audit.toml build AaronsonAmbainis` initially failed with `Could not resolve host: github.com` ([log](lake-build.log)). The cached packages at `<local_path>` matched all nine Git revisions in the shared manifest, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. I used the checker specified at `lean/README.md:67`. Python on this host raised `ValueError: current limit exceeds maximum limit` at `Index/build.py:35` ([log](initial-replay.log)). The [only driver patch](build-changes.diff) catches that error when raising process limits in the copy. The checker and replay program stayed unchanged. All 121 imported Lean sources matched their originals byte for byte. A final [source status check](source-status.txt) was empty.

**Commands and outputs.** From the results directory, the following commands use the saved copy and environment wrappers. `probe/lean.zsh` invokes `lake env lean` under the pinned toolchain. The checker invokes Lean directly with the flags at `Index/build.py:26–28`.

```sh
python3 -B scan.py
zsh build/run.zsh
zsh probe/lean.zsh -R ../build/aaronson-ambainis-proof ../build/aaronson-ambainis-proof/AaronsonAmbainis/Main.lean
zsh probe/lean.zsh Axioms.lean
zsh probe/lean.zsh -o Seed.olean Seed.lean
zsh probe/lean.zsh MeasureProbe.lean
zsh probe/lean.zsh Support.lean
zsh probe/lean.zsh Specializations.lean
python3 -B <repo>/notes/000140-aaronson-ambainis-proof/code/check_lemma.py
python3 -B verify.py
```

Selected literal output from [scan.log](scan.log), [replay.log](replay.log) lines 122, 140–149 and 223–226, and [verification.log](verification.log). The final `exit=0` entries in the individual logs were recorded by the shell.

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
built 121 of 121 modules
built 17 of 17 modules
TRUSTED 8 files, 741 lines
LIBRARY 9 files, 817 lines
CONTROL the ill-typed definition was rejected
CONTROL the wrong proof was rejected
CONTROL the theorem restated as True was rejected
PASS AaronsonAmbainis.simulation_theorem : AaronsonAmbainis.SimulationTheorem (739 declarations replayed)
PASS AaronsonAmbainis.random_oracle_simulation : AaronsonAmbainis.RandomOracleSimulation (13 declarations replayed)
PASS AaronsonAmbainis.influential_variable : AaronsonAmbainis.InfluentialVariable (20 declarations replayed)
PASS AaronsonAmbainis.aaronson_ambainis_conjecture : AaronsonAmbainis.AaronsonAmbainisConjecture (11 declarations replayed)
AXIOMS propext Classical.choice Quot.sound
DONE bad=0
GROUP all acb385664dc9d933 passed
exit=0
Replay matches project.json in order. 29 PASS and 48 PROOF-ONLY. All three controls rejected.
77 of 77 #print axioms results use exactly propext, Classical.choice, Quot.sound.
29 signatures agree across source extraction, #check and replay.
```

[Main import](main.log), [axiom transcript](axioms.log), [measure example](measure.log), [support proof](support.log) and [specializations](specializations.log) all exited successfully. From the Lean probes and [Python run](python-check.log) the pertinent output was

```text
'Audit.boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.applyOriginal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.noMeasurableWitness' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.supportCompatibility' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.onePercent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.shortcuts' depends on axioms: [propext, Classical.choice, Quot.sound]
Python 3.15.2
The example is correct.
Costs (1, 1, 1, 1): the lemma holds for all 65535 nonempty sets, with equality for 153.
Costs (1, 2, 3, 5): the lemma holds for all 65535 nonempty sets, with equality for 153.
```

**Finite check.** `code/check_lemma.py:10–38` sorts requirements by cost, takes the cheapest failure as the largest admissible κ because the hypothesis is strict, and maximizes separately over Q for each member. The requirements intersect at the point obtained by flipping Q from s, so one fails. The loop skips the empty set, for which both sums are zero. Lines 41–62 check the example at 15 integer values for a determinant of degree at most 12 and run both cost vectors. These finite checks support the example only. The general proof stands independently.

**Simplification check.** [Specializations.lean](probe/Specializations.lean) lines 17–25 gives a four-line proof body for the unweighted shortcut lemma from the general determinant theorem. Lines 7–14 obtain the headline numerical guarantee by direct instantiation. Neither requires repeating the larger argument. I found no comparably short replacement for the core determinant or fifth-power simulation proof. No extra axiom, circular premise, global vacuity or failed export was identified.

## Exact signatures of the 29 main exports

All declarations below are in namespace `AaronsonAmbainis`. Paths start at `<repo>/notes/000140-aaronson-ambainis-proof/lean/AaronsonAmbainis/`. The proof bodies are omitted. Each proposition is copied verbatim, including implicit typeclass parameters. The source locations refer to the original note.

### `AaronsonAmbainis.simulation_theorem`

`Simulation.lean:42` and `Statements/Introduction.lean:22–27`

```lean
theorem simulation_theorem : SimulationTheorem

def SimulationTheorem : Prop :=
  ∃ C : ℝ, ∀ (n T : ℕ) (A : QueryAlgorithm (Fin n × Bool) Bool) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 / 2 →
    ∃ g : Complexity.DecisionTree (Fin n) ℝ,
      g.depth ≤ C * T ^ 5 * Real.log (1 / δ) ^ 3 / ε ^ 3 ∧
      (unif (Fin n → Bool)).pr (fun x => ε < |A.acceptance (phaseOracle x) - g.eval x|) ≤ δ
```

### `AaronsonAmbainis.random_oracle_simulation`

`Simulation.lean:61` and `Statements/Introduction.lean:31–37`

```lean
theorem random_oracle_simulation : RandomOracleSimulation

def RandomOracleSimulation : Prop :=
  ∀ (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]
    (T : ℕ) (A : QueryAlgorithm (X × Y) Bool) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ∃ g : Cryptography.QueryAlg X Y ℝ,
      g.AtMost ⌊2 ^ 26 * T ^ 5 * ⌈Real.logb 2 (3 / δ)⌉₊ ^ 3 / ε ^ 3⌋₊ ∧ (∀ H, g.run H ∈ Set.Icc 0 1) ∧
      (unif (X → Y)).pr (fun H => ε < |A.acceptance (standardOracle H) - g.run H|) ≤ δ
```

### `AaronsonAmbainis.influential_variable`

`InfluentialVariable.lean:84` and `Statements/Introduction.lean:51–54`

```lean
theorem influential_variable : InfluentialVariable

def InfluentialVariable : Prop :=
  ∀ (n d : ℕ) (f : (Fin n → Bool) → ℝ) (V : ℝ),
    1 ≤ d → HasCubeDegreeLE f d → (∀ x, f x ∈ Set.Icc 0 1) → (unif (Fin n → Bool)).variance f = V → 0 < V →
    ∃ i, V ^ 3 / (2 ^ 21 * d ^ 8) ≤ bitInfluence f i ∧ V ^ (3 / 2 : ℝ) / (1350 * d ^ 4) ≤ bitInfluenceL1 f i
```

### `AaronsonAmbainis.aaronson_ambainis_conjecture`

`InfluentialVariable.lean:118` and `Statements/Conjecture.lean:19–23`

```lean
theorem aaronson_ambainis_conjecture : AaronsonAmbainisConjecture

def AaronsonAmbainisConjecture : Prop :=
  ∃ C : ℕ, ∀ (n d : ℕ) (p : MvPolynomial (Fin n) ℝ) (ε : ℝ),
    1 ≤ d → p.totalDegree ≤ d → (∀ x ∈ booleanCube n, p.eval x ∈ Set.Icc 0 1) →
    0 < ε → ε ≤ 𝔼 x ∈ booleanCube n, (p.eval x - 𝔼 y ∈ booleanCube n, p.eval y) ^ 2 →
    ∃ i, (ε / d) ^ C ≤ 𝔼 x ∈ booleanCube n, (p.eval x - p.eval (update x i (1 - x i))) ^ 2
```

### `AaronsonAmbainis.certificate_from_degree`

`Certificates.lean:65` and `Statements/ProductSpaces.lean:17–19`

```lean
theorem certificate_from_degree : CertificateFromDegree

def CertificateFromDegree : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ), DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) →
    ∃ W, IsCertificate f W (π ^ 2 * d ^ 2 / 2)
```

### `AaronsonAmbainis.determinant_lemma`

`Determinant.lean:19` and `Statements/ProductSpaces.lean:29–35`

```lean
theorem determinant_lemma : DeterminantLemma

def DeterminantLemma : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (A : Finset (ι → Bool)) (a : ι → ℝ)
    (Q : (ι → Bool) → Finset ι) (κ : (ι → Bool) → ℝ),
    (∀ j, 0 ≤ a j) →
    (∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → S ⊆ Q s → flipBits S s ∈ A) →
    (∀ s ∈ A, ∀ S, ∑ j ∈ S, a j < κ s → Disjoint S (Q s) → flipBits S sᶜ ∉ A) →
    ∑ s ∈ A, κ s ≤ ∑ j, a j * (A.filter fun s => flipBits {j} s ∉ A).card
```

### `AaronsonAmbainis.variance_inequality`

`Concentration/Variance.lean:47` and `Statements/ProductSpaces.lean:41–43`

```lean
theorem variance_inequality : VarianceInequality

def VarianceInequality : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L : ℝ), 0 < L → IsCertificate f W L →
    Ω.law.variance f ^ (3 / 2 : ℝ) ≤ 108 * L * ∑ i, expectedWeight W i * meanChange f i
```

### `AaronsonAmbainis.small_variance`

`Concentration/Variance.lean:96` and `Statements/ProductSpaces.lean:46–49`

```lean
theorem small_variance : SmallVariance

def SmallVariance : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ξ : ℝ), 0 < L → IsCertificate f W L →
    0 < ξ → (∀ i, expectedWeight W i ≤ ξ) →
    Ω.law.variance f ^ (3 / 2 : ℝ) ≤ 108 * L ^ 2 * ξ
```

### `AaronsonAmbainis.influential_coordinate`

`InfluentialVariable.lean:60` and `Statements/ProductSpaces.lean:53–56`

```lean
theorem influential_coordinate : InfluentialCoordinate

def InfluentialCoordinate : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ) (V : ℝ),
    1 ≤ d → DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) → Ω.law.variance f = V → 0 < V →
    ∃ i, V ^ 3 / (2 ^ 23 * d ^ 8) ≤ meanSquareChange f i ∧ V ^ (3 / 2 : ℝ) / (2700 * d ^ 4) ≤ meanChange f i
```

### `AaronsonAmbainis.thin_tails`

`Concentration/Tails.lean:71` and `Statements/ProductSpaces.lean:59–62`

```lean
theorem thin_tails : ThinTails

def ThinTails : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ε m : ℝ) (k : ℕ), 0 < L → IsCertificate f W L →
    0 < ε → 1 ≤ k → (∀ i, expectedWeight W i ≤ ε ^ 3 / (2 ^ 10 * k ^ 2 * L ^ 2)) → IsMedian f m →
    Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k
```

### `AaronsonAmbainis.thin_tails_from_squares`

`Concentration/Tails.lean:94` and `Statements/ProductSpaces.lean:65–69`

```lean
theorem thin_tails_from_squares : ThinTailsFromSquares

def ThinTailsFromSquares : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (W : Ω → Ω.Coord → ℝ) (L ε m : ℝ) (k : ℕ), 0 < L → AreWeights W L →
    (∀ x z, (f z - f x) ^ 2 ≤ changedWeight (W x) x z) →
    0 < ε → 1 ≤ k → (∀ i, expectedWeight W i ≤ ε ^ 6 / (2 ^ 13 * k ^ 2 * L ^ 2)) → IsMedian f m →
    Ω.law.pr (fun x => ε < |f x - m|) ≤ 2 / 2 ^ k
```

### `AaronsonAmbainis.polynomial_simulation`

`Simulation/ProductSpaces.lean:31` and `Statements/ProductSpaces.lean:82–86`

```lean
theorem polynomial_simulation : PolynomialSimulation

def PolynomialSimulation : Prop :=
  ∀ (Ω : ProductSpace) (f : Ω → ℝ) (d : ℕ) (ε : ℝ),
    1 ≤ d → DegreeAtMost d f → (∀ x, f x ∈ Set.Icc 0 1) → 0 < ε → ε ≤ 1 →
    ApproximableInMeanSquare f ε (2 ^ 14 * d ^ 6 / ε ^ (3 / 2 : ℝ)) ∧
    ∀ k : ℕ, 1 ≤ k → ApproximableOnMostInputs f ε (3 / 2 ^ k) (2 ^ 18 * d ^ 6 * k ^ 3 / ε ^ 3)
```

### `AaronsonAmbainis.quantum_simulation`

`Simulation/ProductSpaces.lean:68` and `Statements/ProductSpaces.lean:89–94`

```lean
theorem quantum_simulation : QuantumSimulation

def QuantumSimulation : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (A : QueryAlgorithm O.Query Bool) (T : ℕ) (ε : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 →
    ApproximableInMeanSquare (fun x => A.acceptance (O.oracle x)) ε (2 ^ 17 * T ^ 5 / ε ^ (3 / 2 : ℝ)) ∧
    ∀ k : ℕ, 1 ≤ k →
      ApproximableOnMostInputs (fun x => A.acceptance (O.oracle x)) ε (3 / 2 ^ k) (2 ^ 26 * T ^ 5 * k ^ 3 / ε ^ 3)
```

### `AaronsonAmbainis.simulation_on_product_spaces`

`Simulation/ProductSpaces.lean:101` and `Statements/ProductSpaces.lean:97–101`

```lean
theorem simulation_on_product_spaces : SimulationOnProductSpaces

def SimulationOnProductSpaces : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (A : QueryAlgorithm O.Query Bool) (T : ℕ) (ε δ : ℝ),
    1 ≤ T → A.queries ≤ T → 0 < ε → ε ≤ 1 → 0 < δ → δ ≤ 1 →
    ApproximableOnMostInputs (fun x => A.acceptance (O.oracle x)) ε δ
      (2 ^ 26 * T ^ 5 * ⌈Real.logb 2 (3 / δ)⌉₊ ^ 3 / ε ^ 3)
```

### `AaronsonAmbainis.find_vanishing`

`DisjointSupports.lean:106` and `Statements/DisjointSupports.lean:19–23`

```lean
theorem find_vanishing : FindVanishing

def FindVanishing : Prop :=
  ∀ (Ω : ProductSpace) (U V : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    (a : Ω → U) (b : Ω → V) (A B : ℕ),
    DegreeAtMost A a → DegreeAtMost B b → (∀ x, a x = 0 ∨ b x = 0) →
    ∃ t : QueryTree Ω Bool, t.DepthAtMost (π ^ 2 * A ^ 2 * B / 2) ∧ ∀ x, if t.eval x then b x = 0 else a x = 0
```

### `AaronsonAmbainis.separating_tree`

`DisjointSupports.lean:75` and `Statements/DisjointSupports.lean:42–46`

```lean
theorem separating_tree : SeparatingTree

def SeparatingTree : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    (∀ k, DegreeAtMost A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ t.DepthAtMost (π ^ 2 * A ^ 2 * B / 2)
```

### `AaronsonAmbainis.separating_tree_in_few_rounds`

`DisjointSupports.lean:83` and `Statements/DisjointSupports.lean:49–53`

```lean
theorem separating_tree_in_few_rounds : SeparatingTreeInFewRounds

def SeparatingTreeInFewRounds : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    1 ≤ A → 1 ≤ B → (∀ k, DegreeAtMost A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ ∀ x, t.queries x < π ^ 2 * A ^ 2 * B ∧ t.rounds x < 2 * B
```

### `AaronsonAmbainis.separating_tree_for_subcubes`

`DisjointSupports.lean:98` and `Statements/DisjointSupports.lean:56–60`

```lean
theorem separating_tree_for_subcubes : SeparatingTreeForSubcubes

def SeparatingTreeForSubcubes : Prop :=
  ∀ (Ω : ProductSpace) (K U V : Type) [LinearOrder K] [Finite K] [Nonempty K]
    [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V] (a : K → Ω → U) (b : K → Ω → V) (A B : ℕ),
    (∀ k, SupportIsUnionOfSubcubes A (a k)) → (∀ k, DegreeAtMost B (b k)) → HaveDisjointSupports a b →
    ∃ t : QueryTree Ω K, t.Separates a b ∧ ∀ x, t.queries x ≤ A * B ∧ t.rounds x ≤ B
```

### `AaronsonAmbainis.nondeterministic_degree_bound`

`RationalDegree.lean:15` and `Statements/DisjointSupports.lean:65–69`

```lean
theorem nondeterministic_degree_bound : NondeterministicDegreeBound

def NondeterministicDegreeBound : Prop :=
  ∀ (n A B : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p A → (∀ x, p x ≠ 0 ↔ f x = true) →
    HasCubeDegreeLE q B → (∀ x, q x ≠ 0 ↔ f x = false) →
    Complexity.HasDecisionTree f ⌊π ^ 2 * A ^ 2 * B / 2⌋₊
```

### `AaronsonAmbainis.rational_degree_bound`

`RationalDegree.lean:35` and `Statements/DisjointSupports.lean:72–75`

```lean
theorem rational_degree_bound : RationalDegreeBound

def RationalDegreeBound : Prop :=
  ∀ (n d : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p d → HasCubeDegreeLE q d → (∀ x, q x ≠ 0 ∧ p x / q x = if f x then 1 else 0) →
    Complexity.HasDecisionTree f (5 * d ^ 3)
```

### `AaronsonAmbainis.polynomial_compatibility`

`Compatibility.lean:96` and `Statements/DisjointSupports.lean:87–91`

```lean
theorem polynomial_compatibility : PolynomialCompatibility

def PolynomialCompatibility : Prop :=
  ∀ (Ω : ProductSpace) (d : ℕ) (F G : Law (Ω → ℂ)), 1 ≤ d →
    (∀ f ∈ F.support, IsUnitPolynomial d f) → (∀ i, F.ex (influence · i) ≤ 1 / (15 * d ^ 4)) →
    (∀ g ∈ G.support, IsUnitPolynomial d g) → (∀ i, G.ex (influence · i) ≤ 1 / (15 * d ^ 4)) →
    ∃ f ∈ F.support, ∃ g ∈ G.support, ∃ x, f x * g x ≠ 0
```

### `AaronsonAmbainis.polynomial_compatibility_for_measures`

`Compatibility.lean:103` and `Statements/DisjointSupports.lean:96–104`

```lean
theorem polynomial_compatibility_for_measures : PolynomialCompatibilityForMeasures

def PolynomialCompatibilityForMeasures : Prop :=
  ∀ (Ω : ProductSpace) (d : ℕ) (S T : Type) [MeasurableSpace S] [MeasurableSpace T]
    (F : Measure S) (G : Measure T) [IsProbabilityMeasure F] [IsProbabilityMeasure G]
    (f : S → Ω → ℂ) (g : T → Ω → ℂ), 1 ≤ d →
    (∀ s, IsUnitPolynomial d (f s)) →
    (∀ i, Integrable (fun s => influence (f s) i) F ∧ ∫ s, influence (f s) i ∂F ≤ 1 / (15 * d ^ 4)) →
    (∀ t, IsUnitPolynomial d (g t)) →
    (∀ i, Integrable (fun t => influence (g t) i) G ∧ ∫ t, influence (g t) i ∂G ≤ 1 / (15 * d ^ 4)) →
    ∃ x, 0 < F {s | f s x ≠ 0} ∧ 0 < G {t | g t x ≠ 0}
```

### `AaronsonAmbainis.polynomial_compatibility_conjecture`

`Compatibility.lean:113` and `Statements/DisjointSupports.lean:122–125`

```lean
theorem polynomial_compatibility_conjecture : PolynomialCompatibilityConjecture

def PolynomialCompatibilityConjecture : Prop :=
  ∀ (n d : ℕ) (F G : Measure ((Fin n → Bool) → ℂ)) [IsProbabilityMeasure F] [IsProbabilityMeasure G], 1 ≤ d →
    HasSmallInfluences F d (1 / (15 * d ^ 4)) → HasSmallInfluences G d (1 / (15 * d ^ 4)) →
    ∃ f ∈ F.support, ∃ g ∈ G.support, ∃ x, f x * g x ≠ 0
```

### `AaronsonAmbainis.rational_degree_gap`

`Sharpness/Grid.lean:88` and `Statements/Sharpness.lean:14–17`

```lean
theorem rational_degree_gap : RationalDegreeGap

def RationalDegreeGap : Prop :=
  ∀ d : ℕ, ∃ (n : ℕ) (f : (Fin n → Bool) → Bool) (p q : (Fin n → Bool) → ℝ),
    HasCubeDegreeLE p d ∧ HasCubeDegreeLE q d ∧ (∀ x, q x ≠ 0 ∧ p x / q x = if f x then 1 else 0) ∧
    ∀ D, Complexity.HasDecisionTree f D → d ^ 2 ≤ D
```

### `AaronsonAmbainis.incompatible_polynomials`

`Sharpness/Incompatible.lean:120` and `Statements/Sharpness.lean:21–26`

```lean
theorem incompatible_polynomials : IncompatiblePolynomials

def IncompatiblePolynomials : Prop :=
  ∀ (Y : Type) [Fintype Y] [DecidableEq Y] [Nontrivial Y] (d : ℕ), 2 ≤ d →
    ∃ (n : ℕ) (F G : Law (ProductSpace.uniform (Fin n) Y → ℂ)),
      (∀ f ∈ F.support, IsUnitPolynomial d f) ∧ (∀ i, F.ex (influence · i) ≤ 80 * (Real.logb 2 d / d) ^ 2) ∧
      (∀ g ∈ G.support, IsUnitPolynomial d g) ∧ (∀ i, G.ex (influence · i) ≤ 80 * (Real.logb 2 d / d) ^ 2) ∧
      ∀ f ∈ F.support, ∀ g ∈ G.support, ∀ x, f x * g x = 0
```

### `AaronsonAmbainis.cubic_eavesdropper`

`KeyAgreement.lean:74` and `Statements/KeyAgreement.lean:30–36`

```lean
theorem cubic_eavesdropper : CubicEavesdropper

def CubicEavesdropper : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    1 ≤ qA → 1 ≤ qB → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H,
      (eve t).queries H ≤ π ^ 2 / 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) ∧
      (eve t).queries H < (0.62 : ℝ) * (qA + qB) ^ 3
```

### `AaronsonAmbainis.eavesdropper_in_few_rounds`

`KeyAgreement.lean:92` and `Statements/KeyAgreement.lean:40–44`

```lean
theorem eavesdropper_in_few_rounds : EavesdropperInFewRounds

def EavesdropperInFewRounds : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    1 ≤ qA → 1 ≤ qB → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H, (eve t).queries H < π ^ 2 * qA ^ 2 * qB ∧ (eve t).rounds H < 2 * qB
```

### `AaronsonAmbainis.eavesdropper_for_classical_alice`

`KeyAgreement.lean:101` and `Statements/KeyAgreement.lean:47–51`

```lean
theorem eavesdropper_for_classical_alice : EavesdropperForClassicalAlice

def EavesdropperForClassicalAlice : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [Nonempty Key]
    (P : Protocol O (Option Key) (Option Key)) (qA qB : ℕ),
    P.conversation.AliceQueriesClassically → P.QueriesAtMost qA qB → P.KeysNeverDiffer →
    ∃ eve, P.KeyIsFoundBy eve ∧ ∀ t H, (eve t).queries H ≤ qA * qB ∧ (eve t).rounds H ≤ qB
```

### `AaronsonAmbainis.quantum_last_message`

`KeyAgreement.lean:112` and `Statements/KeyAgreement.lean:57–64`

```lean
theorem quantum_last_message : QuantumLastMessage

def QuantumLastMessage : Prop :=
  ∀ (Ω : ProductSpace) (O : QuantumAccess Ω) (Key : Type) [Fintype Key] [DecidableEq Key] [Nonempty Key]
    (P : Protocol O Unit Unit) (M : LastMessage P Key) (qA qB : ℕ),
    M.QueriesAtMost qA qB → (∀ H t a b, a ≠ b → M.prob id H t a b = 0) →
    ∃ eve : List P.Message → QueryTree Ω (Key → Op M.Register → Op M.Register), ∀ t H,
      (eve t).queries H ≤ 4 * π ^ 2 * min (qA ^ 2 * qB : ℝ) (qA * qB ^ 2) ∧
      IsInstrument ((eve t).eval H) ∧
      ∀ k a b, M.prob ((eve t).eval H k) H t a b = if a = k ∧ b = k then M.prob id H t k k else 0
```

