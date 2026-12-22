# Lean 4 claim-vs-proven audit · 000178

**Graph isomorphism in time n^O(log n)**  
Repository commit `a9d52cd52f439085d5bcb306a8c318cd258878e9` · 22 December 2026

## Verdict

**The two headline graph bounds hold as conditional deterministic Turing-machine theorems.** The general result requires Schreier and Cameron. The bounded-degree result requires Schreier and Grohe–Neuen–Schweitzer (GNS). One machine and one exponent constant work across the graph sizes in each theorem. The bounded-degree machine receives only the graph pair.

Lean 4.34.1 compiled all **102 note modules** and **107 shared modules** from source. All **48 manifest targets** report exactly `[propext, Classical.choice, Quot.sound]`. Across 3,049 note constants, Lean reported zero direct axioms and zero dependencies outside that list. The three group-theory assumptions occur as explicit premises in the theorem types. A clean axiom list does not discharge them.

**No verified undisclosed gap, vacuous main hypothesis, or counterexample to an exported statement was found.** A separate Lean proof shows why the polynomial input-size qualification for strings matters. The authors also disclose a distinction between the paper's restricted-string algorithm and the one formalized in Lean.

### Scope and paths

| Prefix | Absolute directory |
|---|---|
| N | `<repo>/notes/000178-graph-isomorphism-n-log-n` |
| G | `<repo>/notes/000178-graph-isomorphism-n-log-n/lean/GraphIsomorphism` |
| P | `<repo>/notes/000017-index-of-encryption-and-complexity-notes` |
| S | `<repo>/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared` |
| R | `<audit_root>/megaswarm/000178-graph-isomorphism-n-log-n/results` |

All line numbers are one-based. The file inventory gives full paths and hashes. N/README.md and N/lean/README.md were reviewed alongside the paper's TeX sources. There is **no SOUNDNESS.md** anywhere in N. The main disclosures are N/README.md:41–47, N/lean/README.md:3–24,51–58 and N/tex/intro.tex:16,40–42. N/lean/project.json:5–18 identifies the trusted statement files and imports. Lines 19–70 name eight headline results and forty additional checks.

## What is proven

The entries below use namespace `GraphIsomorphism`. The abbreviations S, C and GNS in the hypothesis column mean `Schreier`, `Cameron` and `GroheNeuenSchweitzer`. The exact Lean types follow in Appendix A. The source of each running-time claim is N/tex/intro.tex:18–42 and N/lean/README.md:30–36.

| Result and proof | Hypotheses | Output and scope |
|---|---|---|
| `string_isomorphism` · G/Main.lean:29–34 | S, C | All string isomorphisms inside the generated group, represented by one coset or the empty set. Time polynomial in input length and n^⌊log₂ n⌋. |
| `isomorphism_of_graphs` · G/Main.lean:38–43 | S, C | Boolean iff there exists a graph isomorphism. G/Sanity.lean:224–230 gives the explicit n^(c⌊log₂ n⌋) bound for n ≥ 2. |
| `automorphism_group` · G/Main.lean:46–52 | S, C | A generator list whose closure consists exactly of adjacency-preserving permutations. Same general time bound. |
| `coset_intersection` · G/Main.lean:55–62 | S, C | A description denoting exactly the intersection, including empty inputs and empty intersections. Same input-length convention as for strings. |
| `restricted_string_isomorphism` · G/Main.lean:65–72 | S, GNS | Given d ≥ 2 and a group promised in Γ_d, returns all solutions. Time polynomial in input length and n^⌊log₂ d⌋. |
| `bounded_degree` · G/Main.lean:76–86 | S, GNS | Correct for every pair. Uses max(2, Δ(X)) for the first graph X. G/Sanity.lean:234–241 gives n^(c⌊log₂ d⌋) for n,d ≥ 2 and Δ(X) ≤ d, with no extra degree restriction on Y. |
| `reducible_functions`, `reducible_problems` · G/Main.lean:90–100 | S, C, specified reduction | Transfers the general bound to a function or decision problem in the encoded input length. The premise is a polynomial-time reduction to graph isomorphism. |
| `code_equivalence` · G/Main.lean:104–109 | S, C, fixed coded finite field, both hulls trivial for correctness | Permutation equivalence for two k-by-n generator matrices. Dependent rows allowed. Time applies to all such matrix pairs. Correctness is conditional on both hulls. |

### Why the time and answer specifications have content

* **Machine model.** S/Complexity/Definitions/TuringMachine.lean:20–37,41–73 fixes finitely many states and tapes, read-only input, two-way unbounded work tapes initially blank, and a deterministic action on scanned symbols. Each step emits at most one bit. Halting is absorbing. `Outputs` requires both halt and exact output at the allotted step. S/Complexity/Definitions/PolyTime.lean:19–30 quantifies one machine and one natural exponent before all inputs. Machine existence does not supply an extracted, practical solver.
* **Encodings.** S/Complexity/Definitions/Encoding.lean:25–39,51–52,73–90,98–123,165–183 uses injective tree encodings, unary naturals, tables for finite functions and a subtype encoding omitting proof objects. Only valid codes are required. A bit list in this representation and its raw bitstream can have different lengths. G/Definitions.lean:21–58 fixes the input fields and adjacency representation. G/InputOutput.lean:20–55,59–85 proves the description round trip for cosets and the equivalence with Mathlib graph isomorphism. Switching the paper's right action to Lean's left action is documented at G/Definitions.lean:8–10.
* **Time normalization.** With L the encoded length, the exact budget is (L + T + 1)^c. G/Statements.lean:7–10 and N/tex/intro.tex:16 disclose polynomial input size for the n-only shorthand. Generator lists, bit-string letters and redundant matrix rows have no intrinsic polynomial cap in their types. For graphs, G/Sanity.lean:208–220 proves absorption of L whenever T ≥ n ≥ 2. The Boolean results cover n = 0 and 1 through `PolyTimeIn` as well. The convention d ≥ 2 in N/tex/intro.tex:29–35 avoids log 0 or a zero exponent at d = 1.
* **Removing padding.** G/Algorithms.lean:20–36 and G/InputOutput.lean:92–98 link the internal padded input to the external budget. S/Complexity/Machines/Time.lean:117–132 proves the power-padding equivalence. S/Complexity/PolyTime/Bridge.lean:53–66 connects polynomial computation on trees to machine steps. Padding never appears in the final graph input.
* **Reductions.** S/Complexity/Definitions/Oracle.lean:17–45,51–58 bounds the number of rounds, adaptive query computation, query length and actual transcript length. G/Reductions.lean:17–44 bounds vertices by question length and simulates the rounds. G/Sanity.lean:193–205 embeds many-one reductions. This oracle is a deterministic function. No random oracle, ideal signature scheme, computational hardness or probabilistic security premise appears in the results.
* **Codes.** G/Definitions.lean:67–71 and G/Statements.lean:68–76 use a common row count k, a fixed field with its encoding and the ordinary intersection with the dual. G/Codes.lean:23–32,43–54,76–83 and G/Main.lean:104–109 connect the matrix test to this promised relation. The paper explicitly excludes a general result for self-orthogonal codes at N/tex/intro.tex:37–38. No claim about encryption security follows from the statement.

### What the proof establishes about the algorithm

The following checks track the major explanatory claims in N/README.md:9–39 and the intermediate results in N/lean/README.md:37–49. They also identify assumptions used internally which disappear from the final signatures.

| Claim | Evidence and qualification |
|---|---|
| Candidate permutations have a short representation. | G/Definitions.lean:21–43 explicitly allows no candidates. G/InputOutput.lean:20–46 and S/Complexity/PermGroups/Canonical.lean:79–105 recover generators. S/Complexity/PermGroups/Rules.lean:155–172 bounds subgroup and coset encodings. One coset represents a surviving branch, without enumerating n! permutations at input. |
| A search can pin a few more points and still make progress. | G/Groups/Definitions.lean:37–56 defines the chain count, orbit height and weight. G/Groups/Chains.lean:246–255 proves 2^(copies+1) ≤ n² given Schreier, n ≥ 2 and an orbit of size ≤ n. G/Deduction/SixPins.lean:117–125 and G/Deduction/Search.lean:180–189,240–263 give six-pin progress and the pattern-or-complete-read conclusion under room and giant-action conditions. These pins differ from the five image guesses in the halving step. |
| A summary is matched to narrow the candidates. | G/Configurations/WeisfeilerLeman.lean:139–186 and G/Configurations/Computing.lean:57–80 handle refinement. G/Configurations/Base/Main.lean:135–145 requires coherence, homogeneity through h ≥ 6, failure at h+1 and enough arity. G/Configurations/Parts/Main.lean:20–34,109–110,140–146 handles the featureless and unmatched cases. G/Matching/Main.lean:93–112 obtains a containing coset with lost symmetry, given the asymmetric relation, partition, size, arity, time and query premises. A containing coset may still have non-solutions. |
| A deduction solves the instance or keeps a single smaller group. | G/Deduction/Setting.lean:17–29,38–52 requires the reduced-instance solver and defines strict subgroup inclusion, kernel containment and preservation of every solution. G/Deduction/Main.lean:89–123 gives the disjunction. G/Luks/OneNode.lean:127–150,156–177,244–261 pays for coset branching and for a deduction followed by one continuation. The illustration of shrinking by the size of S concerns kernel orbits in the transitive block example at N/tex/recursion.tex:11–21,55. The formal general cost argument uses scale and weight, without requiring the entire encoded input to shrink by that factor. |
| Repeated deductions have additive costs. | G/Halving/Large.lean:45–53 constructs the large groups subject to a threshold. G/Halving/LargeFirst.lean:188–211,282–312 handles reduced instances and bounds the iterations using strict decrease of log₂ group order. G/Luks/Main.lean:54–60,77–108,138–150 and G/Luks/Matrices.lean:90–98 bound ordinary strings and matrices using explicit resources, invariance, tameness and thickness. The final applications supply these in G/Algorithms.lean:62–98,100–117. |
| Five guesses suffice for halving. | G/Configurations/Definitions.lean:13–40 requires a coherent arity-7 first coloring, homogeneous on singletons and failing homogeneity through six. G/Halving/Guesses.lean:131–146,148–186 chooses at most four entries and one extra point, enumerating at most m⁵ images. G/Halving/ThreeCases.lean:21–37 gives the three splitting criteria. The bounded quantity is alternating-section thickness, defined at G/Groups/Definitions.lean:19–23. G/Halving/LargeFirst.lean:100–112 uses ⌈m/2⌉ for big queries. The rook board in N/README.md:33–35 illustrates one case. These are claims about the specified queries and their search cosets, with no universal five-vertex bound on graph bases. |
| Recursion eliminates the oracle. | G/Oracles/Definitions.lean:23–54 charges a finite set of distinct needed questions and requires a correct answer or a fresh question for every history. G/Oracles/Recursion.lean:229–261 requires small inputs, bounded outputs, positive bounded prices and a uniform one-unit saving under extensions. G/Halving/Budget.lean:15–16,49–65 and G/Halving/Recurrence.lean:18–29,49–74,88–115 implement that saving. For ℓ = ⌈log₂ m⌉, child digit bounds are ℓ−1 and ℓ−⌊ℓ/4⌋. The budget 2^(16(C+1)ℓ²) gives quasipolynomial time. The call at lines 111–115 uses the silent oracle, which permits no queries, then G/Oracles/Rules.lean:17–25 yields ordinary polynomial computation. |

## What is assumed and how it is disclosed

The following three predicates are premises to implications. They are neither global Lean axioms nor proved instances of classification. The intended finiteness and nontriviality conditions prevent accidental degree-zero or degree-one requirements in the order bounds. Appendix A reproduces their definitions.

| Premise | Meaning and disclosure |
|---|---|
| `Schreier` · G/Classification.lean:21–25 | For every finite noncommutative simple group, its automorphism group modulo inner automorphisms is solvable. N/lean/README.md:20 cites Dixon–Mortimer. N/tex/prelim.tex:50–52 quotes the result. |
| `Cameron` · G/Classification.lean:29–46 | A single c works for all finite primitive actions of degree m ≥ 2. Either the group lies between the specified alternating product and wreath product after relabeling, or its order is ≤ m^(c⌊log₂ m⌋). N/lean/README.md:21 and N/tex/prelim.tex:55–62 attribute this to Maróti. G/Sanity.lean:55–84 derives the predicate from another explicit hypothesis including a numerical bound on the exceptions. It does not prove that hypothesis. |
| `GroheNeuenSchweitzer` · G/Classification.lean:48–53 | One c works uniformly for all d ≥ 2 and primitive Γ_d groups, replacing ⌊log₂ m⌋ by ⌊log₂ d⌋. N/lean/README.md:22–24 and N/tex/degree.tex:3–9 explicitly say this collects several cases. G/Groups/Gamma.lean:136–140,155–158 proves GNS implies Cameron by choosing d = m. |

The paper's references identify the intended external mathematics. This audit checked the formal premises against the local text and did not independently certify the cited literature, its case coverage or CFSG. G/Groups/CompositionFactors.lean:11–26 proves the equivalence between the kernel-chain definition of Γ_d and the composition-series condition for finite groups. G/Groups/Tame.lean:86–115,141–163 derives the order bounds needed internally, allowing a larger exponent than N/tex/degree.tex:11–13. There is no fourth order-bound premise in the exported results.

**Vacuity checks.** G/Sanity.lean:23–53,86–109 covers bounded degrees, the intended wreath actions, giants, a negative Cameron example and positive and negative Γ_d examples. Lines 111–137 distinguish two chain counts, 166–175 gives a query, and 177–191 distinguishes repetition codes with and without trivial hull. R/Probes.lean:7–18 additionally proves that both graph decision outcomes occur for n = d = 2, using empty and complete graphs. These are checks on domains and definitions. They cannot establish all three universal premises.

## Differences, counterexample search and simplification

**Disclosed scope differences**

1. N/tex/intro.tex:26–30 and N/tex/degree.tex:3,15–20 discuss the same string algorithm running faster on Γ_d groups. The formal restricted machine takes unary d as part of the input, with a membership promise. It can use d to branch on group order at G/Luks/Choice.lean:79–97. This proves the promised version. It leaves open the stronger claim about the runtime of the particular d-blind procedure in the paper. N/tex/intro.tex:42 and N/lean/README.md:53 explicitly flag this. Graph isomorphism has no such gap. G/Main.lean:76–86 computes the parameter from X, and G/Degree/Algorithm.lean:26–45,78–105 processes components via rooted layers.
2. N/tex/halving.tex:3–6,32–40,47–50 has m⁹ larger queries up to m/2 points. N/lean/README.md:54–58 describes the changes in the proof, including different counting methods, s² in place of 2s for matching, m⁶ in place of m³ for the restricted large-groups step and m¹² at ⌈m/2⌉ in the final allowance. See G/Matching/Main.lean:93–103, G/Halving/LargeFirst.lean:282–286 and G/Halving/Guesses.lean:166–186. These are bounds on weighted query budgets. The formal result does not certify the exact paper counts or individual instruction traces. The Lean README also excludes Remarks 6.5 and 8.3.
3. N/README.md:43–47 and N/tex/context.tex:23–35 describe impractical constants, a brute-force affine example with n^Θ(log n) work on some string inputs, and the absence of canonization. The formal upper bounds give no matching runtime lower bound or canonical form. The previous-algorithm comparisons, independent-discovery claim and acknowledgment of Hajiaghayi and JafariRaviz at N/README.md:5–9,15–17 and N/tex/context.tex:17–23 are contextual claims outside the formal proof.

**Executable boundary test.** R/Boundary.lean:10–38 proves that a deterministic machine has the same configuration after t steps on two words sharing a prefix of at least t bits. Lines 40–61 construct actual `StringInput` codes with t repeated identity generators. Only the second string changes. Lines 63–81 prove `Audit.noUniformTime`. For every positive n, machine M and budget t, one input admits the identity while the other admits no matching permutation. M cannot return correct descriptions for both within t. Thus an n-only time bound on arbitrary-length presentations would be false. The actual formal claim charges L and the paper assumes polynomial size. **This test refutes only the stronger reading.**

**Threshold check.** G/Strings/Instances.lean:12–13 and G/Halving/LargeFirst.lean:20–24 require (1440·(⌊log₂ m⌋+1))³² ≤ m along with other hypotheses. R/Probes.lean:20–24 checks this inequality at 2^633 and 2^634 and proves both comparisons by ordinary `decide`. The first fails and the second passes. The phrase “at least 2⁶³³” at N/lean/README.md:56 is a lower bound. No exact starting size follows from this test. G/Halving/LargeThreshold.lean:51–55,77–82 and G/Halving/Recurrence.lean:22–29,90–104 choose a sufficiently large constant existentially. G/Halving/Tables.lean:48–68,144–148 uses a finite table after normalizing colors on bounded-length tuples, so the base case requires no input-dependent advice.

**Simplification.** R/Specialize.lean:7–13 specializes the bounded-degree machine to d = n using R/Probes.lean:7–9. This short proof recovers the general graph conclusion if one already assumes GNS and Schreier. It increases the hypothesis strength compared with G/Sanity.lean:224–230, which only needs Cameron alongside Schreier. I found no dramatic shortcut preserving the original weaker assumptions and no reason to remove the separate general proof.

## Source and verification record

R/inventory.tsv gives one row per compiled source, with absolute path, line count, SHA-256 and heading. R/declarations.tsv indexes note declaration headers. R/deps.json gives the local import graph. R/inspect_sources.py reads every source, compares the copies byte for byte, checks the pinned revisions and scans raw text including comments. The results are in R/scan.log and R/scan-hits.txt. All 102 note modules fall in the import closure of `GraphIsomorphism.Sanity`.

* In the 13,992 note lines the requested red flags have zero occurrences, including `sorry`, `axiom`, `opaque`, `native_decide`, `partial` and any preexisting `#print axioms`. The three local macros at G/Configurations/Basic.lean:18–27 and G/Oracles/Rules.lean:207–208 expand to tactics. Noncomputable sections allow classical definitions. Existence of the time-bounded machine is a separate proof obligation.
* The 107 imported shared modules contain 33 raw hits for `partial`. Two are prose at S/Complexity/PermGroups/DisjointUnions.lean:7 and S/Complexity/PolyTime/Search/Elimination.lean:17. The 31 definitions are tactic helpers at S/Complexity/PolyTime/Calculus/Tactic.lean:146,155,167,228,269, S/Complexity/PolyTime/Calculus/Tagged.lean:95, S/Complexity/PolyTime/Machine/Poly.lean:85, S/Complexity/PolyTime/Tactic.lean:68,94,147,180 and S/LinearAlgebra/GrowthTactic.lean:93–617. R/scan-hits.txt lists every line. The shared scan also found zero `sorry`, `axiom`, `opaque` and `native_decide` tokens.
* G/Statements.lean defines propositions. Axiom output alone cannot reveal their premises, so R/Check.lean both prints the definitions and runs `#check @...` and `#print axioms` on each manifest target. R/All.lean additionally runs Lean's `collectAxioms` over constants by originating note module, including generated declarations. It fails on a direct axiom, an unexpected dependency or a module count other than 102. The audit accepts only `propext`, `Classical.choice` and `Quot.sound`. The distinction matters because ordinary explicit hypotheses are part of the type.

### Commands and observed output

The working directory for the following commands was R. N/lean/lakefile.toml:1–6 delegates to the sibling project. I copied the note sources and shared library under R/lean, retained the pinned manifest and toolchain, and limited the copied Lake configuration to the two libraries. P/lakefile.toml:3–18,838–841 supplies the options, dependency and source globs. The first build stopped at dependency resolution.

```text
$ lean --version
$ lake --version
$ lake build GraphIsomorphism
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
lake build GraphIsomorphism exit 1
info: mathlib: cloning https://github.com/leanprover-community/mathlib4
info: stderr:
Cloning into '<audit_root>/megaswarm/000178-graph-isomorphism-n-log-n/results/.lake/packages/mathlib'...
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
```

I then used a minimal offline Lake environment (`offline.toml`) with read-only library paths set by `offline.sh`. The nine cached dependency repositories matched every revision in P/lake-manifest.json, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. R/compile.py invokes the pinned Lean compiler in dependency order under `lake -f offline.toml env`. It uses `--tstack=65536 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false`, a source root and a local output path. This checked each source separately, including Main and Sanity. I relied on the installed Lean toolchain and cached dependency artifacts. I did not rebuild Mathlib, run the repository-wide checker, or independently replay the kernel.
 
Selected output from [compile.log](compile.log), [scan.log](scan.log) and [verify.log](verify.log) follows.

```text
$ ./offline.sh python3 -u compile.py
Total modules 209
lean/shared/Shared/Complexity/PolyTime/Machine/Stacks.lean:56:42: warning: Cmd.seq does not have a doc string
422.2s [208/209] GraphIsomorphism.Main exit 0 lean --tstack=65536 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -R lean -o olean/GraphIsomorphism/Main.olean lean/GraphIsomorphism/Main.lean
428.5s [209/209] GraphIsomorphism.Sanity exit 0 lean --tstack=65536 -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -R lean -o olean/GraphIsomorphism/Sanity.olean lean/GraphIsomorphism/Sanity.lean
success 209 failed [] blocked 0
$ python3 inspect_sources.py
Sanity import closure including itself (note + shared) 209 outside closure []
project.json targets 8 + 40
GraphIsomorphism files=102, lines=13992, headers=1206, sorry=0, sorryAx=0, admit=0, axiom=0, axioms=0, opaque=0, native_decide=0, partial=0, unsafe=0, extern=0, implemented_by=0, run_tac=0, run_cmd=0, ofReduceBool=0, ofReduceNat=0, trustCompiler=0, set_option=0, initialize=0, macro=3, elab=0, noncomputable=96, #print axioms=0
Shared files=107, lines=14715, sorry=0, sorryAx=0, admit=0, axiom=0, axioms=0, opaque=0, native_decide=0, partial=33, unsafe=0, extern=0, implemented_by=0, run_tac=0, run_cmd=0, ofReduceBool=0, ofReduceNat=0, trustCompiler=0, set_option=0, initialize=0, macro=4, elab=5, noncomputable=84, #print axioms=0
$ ./verify.sh
./offline.sh lean -o olean/Check.olean Check.lean >check.log
Check exit 0
./offline.sh lean -o olean/All.olean All.lean >all.log
All exit 0
./offline.sh lean -o olean/Boundary.olean Boundary.lean >boundary.log
Boundary exit 0
./offline.sh lean -o olean/Probes.olean Probes.lean >probes.log
Probes exit 0
./offline.sh lean -o olean/Specialize.olean Specialize.lean >specialize.log
Specialize exit 0
Unique targets with axiom output: 48
Compiled modules: 209 of which note: 102
modules=102 constants=3049 theorem_entries=2172 direct_axioms=0 extra_dependencies=0
```

The only compiler warning concerned a missing docstring in S/Complexity/PolyTime/Machine/Stacks.lean:56. R/source.sha256 covers all 128 files in N. Rechecking the hashes and the note's Git status after compilation gave the results below.

```text
$ shasum -a 256 -c "$R/source.sha256" | grep -c ": OK$"   # in N
128
$ git -C "$N" status --short -- .
exit 0
```

The full inferred types and axiom output appear in [check.log](check.log) lines 1–402. Lines 403–518 print the propositions and machine definitions. The per-module totals are in [all.log](all.log). Selected output and the supplementary Lean checks follow.

```text
'GraphIsomorphism.string_isomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.isomorphism_of_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.automorphism_group' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.coset_intersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.restricted_string_isomorphism' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.bounded_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.reducible_problems' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.code_equivalence' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.turing_machine_for_graphs' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.turing_machine_for_bounded_degree' depends on axioms: [propext, Classical.choice, Quot.sound]
'GraphIsomorphism.reducible_functions' depends on axioms: [propext, Classical.choice, Quot.sound]
```

```text
$ cat boundary.log
Audit.noUniformTime (n : ℕ) (pos : 0 < n) (M : TuringMachine) (t : ℕ) :
  ¬∀ (b : Bool), ∃ C, M.Outputs (encode (sample n t b)) (encode C) t ∧ described C = (sample n t b).isomorphisms
'Audit.noUniformTime' depends on axioms: [propext, Classical.choice, Quot.sound]
$ cat probes.log
[(633, false), (634, true)]
'Audit.numeric' depends on axioms: [propext]
'Audit.outcomes' depends on axioms: [propext, choice, Quot.sound]
'Audit.max_le' depends on axioms: [propext, choice, Quot.sound]
$ cat specialize.log
Audit.generalViaDegree (schreier : Schreier) (gns : GroheNeuenSchweitzer) :
  ∃ M c,
    ∀ (n : ℕ),
      2 ≤ n →
        ∀ (X Y : SimpleGraph (Fin n)),
          ∃ answer,
            M.Outputs (encode ⟨n, (X, Y)⟩) (encode answer) (n ^ (c * Nat.log 2 n)) ∧ (answer = true ↔ Nonempty (X ≃g Y))
'Audit.generalViaDegree' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The supplementary sources are [Boundary.lean](Boundary.lean), [Probes.lean](Probes.lean) and [Specialize.lean](Specialize.lean). The axiom name `choice` in the probe output is shortened by `open Classical`. The audit probes are separate from the note and are never imported by the original theorems.

## Appendix A · Exact main statements

All declarations in this appendix are in namespace `GraphIsomorphism`. Proof terms are omitted. The source uses `open Complexity Equiv` in Statements and Sanity, `open Complexity Equiv PermGroups` in Main and `open Equiv MulAction` in Classification. For the complete list of 48 elaborated types with implicit parameters, see [Check.lean](Check.lean) and [check.log](check.log).

### Exported declarations

```lean
-- G/Main.lean:29
theorem string_isomorphism : StringIsomorphism

-- G/Main.lean:38
theorem isomorphism_of_graphs : IsomorphismOfGraphs

-- G/Main.lean:46
theorem automorphism_group : AutomorphismGroup

-- G/Main.lean:55
theorem coset_intersection : CosetIntersection

-- G/Main.lean:65
theorem restricted_string_isomorphism : RestrictedStringIsomorphism

-- G/Main.lean:76
theorem bounded_degree : BoundedDegree

-- G/Main.lean:99
theorem reducible_problems : ReducibleProblems

-- G/Main.lean:104
theorem code_equivalence : CodeEquivalence
```

### Bodies of the statement predicates

G/Statements.lean:17–76 specifies the named propositions and the restricted input. The declarations below preserve the original local opens.

```lean
/-- **Theorem 1.1.** String isomorphism on `n` points can be solved in time `n ^ O(log n)`. -/
def StringIsomorphism : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : StringInput, Description I.n,
      PolyTimeIn (fun I => I.n ^ Nat.log 2 I.n) solve ∧ ∀ I, described (solve I) = I.isomorphisms

/-- **Corollary 1.2.** Isomorphism of graphs with `n` vertices can be decided in time `n ^ O(log n)`. -/
def IsomorphismOfGraphs : Prop :=
  Schreier → Cameron →
    ∃ test : GraphPair → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) test ∧ ∀ n X Y, test ⟨n, X, Y⟩ ↔ Nonempty (X ≃g Y)

/-- **Corollary 1.2, continued.** Generators of the automorphism group of a graph can be computed in the same time. -/
def AutomorphismGroup : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : Σ n : ℕ, SimpleGraph (Fin n), List (Perm (Fin I.1)),
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) solve ∧
        ∀ n X g, g ∈ generated (solve ⟨n, X⟩) ↔ ∀ v w, X.Adj (g v) (g w) ↔ X.Adj v w

/-- **Corollary 1.2, continued.** So can the intersection of two cosets of permutation groups of degree `n`. -/
def CosetIntersection : Prop :=
  Schreier → Cameron →
    ∃ solve : ∀ I : Σ n : ℕ, Description n × Description n, Description I.1,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) solve ∧
        ∀ n C D, described (solve ⟨n, C, D⟩) = described C ∩ described D

/-- A number `d ≥ 2`, and an input of string isomorphism whose group is in `Γ_d`. -/
abbrev RestrictedInput : Type := {I : ℕ × StringInput // 2 ≤ I.1 ∧ InGamma I.1 (generated I.2.generators)}

/-- **Theorem 1.3.** String isomorphism on `n` points for groups in `Γ_d` can be solved in time `n ^ O(log d)`. -/
def RestrictedStringIsomorphism : Prop :=
  Schreier → GroheNeuenSchweitzer →
    ∃ solve : ∀ I : RestrictedInput, Description I.1.2.n,
      PolyTimeIn (fun ⟨(d, I), _⟩ => I.n ^ Nat.log 2 d) solve ∧
        ∀ d I h, described (solve ⟨(d, I), h⟩) = I.isomorphisms

open Classical in
/-- **Corollary 1.4.** Isomorphism of graphs with `n` vertices and maximum degree at most `d ≥ 2` can be decided in time
`n ^ O(log d)`. The machine works on all pairs of graphs, and only the degree of the first one counts. -/
def BoundedDegree : Prop :=
  Schreier → GroheNeuenSchweitzer →
    ∃ test : GraphPair → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 (max 2 I.2.1.maxDegree)) test ∧
        ∀ n X Y, test ⟨n, X, Y⟩ ↔ Nonempty (X ≃g Y)

/-- **The remark after Corollary 1.4.** A problem that can be decided in polynomial time with an oracle for graph
isomorphism can be decided without one in time `n ^ O(log n)`, on inputs of `n` bits. -/
def ReducibleProblems : Prop :=
  Schreier → Cameron → ∀ (α : Type) [Coded α] (A : Set α), CookReduces A {I : GraphPair | Nonempty (I.2.1 ≃g I.2.2)} →
    ∃ test : α → Bool, PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) test ∧ ∀ a, test a ↔ a ∈ A

open LinearCode in
/-- **The same remark, continued.** Over a fixed finite field, however its elements are written, permutation
equivalence of linear codes of length `n` with trivial hull can be decided in time `n ^ O(log n)`. -/
def CodeEquivalence : Prop :=
  Schreier → Cameron → ∀ (F : Type) [Field F] [Finite F] [Coded F],
    ∃ test : CodePair F → Bool,
      PolyTimeIn (fun I => I.1 ^ Nat.log 2 I.1) test ∧
        ∀ n k G H, HasTrivialHull (ofGenerator G) → HasTrivialHull (ofGenerator H) →
          (test ⟨n, k, G, H⟩ ↔ (ofGenerator G).PermEquivalent (ofGenerator H))
```

### Additional public results

```lean
-- G/Main.lean:88–92
open Classical in
/-- Whatever can be computed in polynomial time with an oracle for graph isomorphism, be it a bit or a longer answer. -/
theorem reducible_functions (schreier : Schreier) (cameron : Cameron) {α β : Type} [Coded α] [Coded β] {f : α → β}
    (reduces : PolyTimeWith (fun I : GraphPair => decide (Nonempty (I.2.1 ≃g I.2.2))) f) :
    PolyTimeIn (fun a => codeLength a ^ Nat.log 2 (codeLength a)) f

-- G/Sanity.lean:224–227
theorem turing_machine_for_graphs (schreier : Schreier) (cameron : Cameron) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n, 2 ≤ n → ∀ X Y : SimpleGraph (Fin n), ∃ answer : Bool,
      M.Outputs (encode (⟨n, X, Y⟩ : GraphPair)) (encode answer) (n ^ (c * Nat.log 2 n)) ∧
        (answer ↔ Nonempty (X ≃g Y))

-- G/Sanity.lean:232–237
open Classical in
/-- The same for Corollary 1.4. The machine is not told `d`. -/
theorem turing_machine_for_bounded_degree (schreier : Schreier) (gns : GroheNeuenSchweitzer) :
    ∃ (M : TuringMachine) (c : ℕ), ∀ n, 2 ≤ n → ∀ d, 2 ≤ d → ∀ X Y : SimpleGraph (Fin n), X.maxDegree ≤ d →
      ∃ answer : Bool, M.Outputs (encode (⟨n, X, Y⟩ : GraphPair)) (encode answer) (n ^ (c * Nat.log 2 d)) ∧
        (answer ↔ Nonempty (X ≃g Y))
```

### Classification premises

G/Classification.lean:23–25,27,31–33,37–39,44–46,51–53 defines the following predicates.

```lean
def Schreier : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T], ¬IsMulCommutative T →
    Group.IsSolvable (MulAut T ⧸ (MulAut.conj : T →* MulAut T).range)

variable {Ω : Type}

def ActsAs {k j r : ℕ} (φ : Ω ≃ (Fin r → Set.powersetCard (Fin k) j)) (g : Perm Ω)
    (σ : Fin r → Perm (Fin k)) (π : Perm (Fin r)) : Prop :=
  ∀ ω i, φ (g ω) (π i) = σ i • φ ω i

def IsCameron (k j r : ℕ) (P : Subgroup (Perm Ω)) : Prop :=
  1 ≤ r ∧ 1 ≤ j ∧ 2 * j ≤ k ∧ ∃ φ : Ω ≃ (Fin r → Set.powersetCard (Fin k) j),
    (∀ g ∈ P, ∃ σ π, ActsAs φ g σ π) ∧ ∀ σ, (∀ i, σ i ∈ alternatingGroup (Fin k)) → ∃ g ∈ P, ActsAs φ g σ 1

def Cameron : Prop :=
  ∃ c : ℕ, ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω] (P : Subgroup (Perm Ω)), IsPreprimitive P Ω →
    (∃ k j r, IsCameron k j r P) ∨ Nat.card P ≤ Nat.card Ω ^ (c * Nat.log 2 (Nat.card Ω))

def GroheNeuenSchweitzer : Prop :=
  ∃ c : ℕ, ∀ d, 2 ≤ d → ∀ (Ω : Type) [Finite Ω] [Nontrivial Ω] (P : Subgroup (Perm Ω)), IsPreprimitive P Ω →
    InGamma d P → (∃ k j r, IsCameron k j r P) ∨ Nat.card P ≤ Nat.card Ω ^ (c * Nat.log 2 d)
```

## Appendix B · Source and Lean output index

Every name in this table is in the `GraphIsomorphism` namespace. The last column gives the lines of [check.log](check.log) with the full inferred type and axiom result.

| Manifest name | Declaration | Output lines |
|---|---|---|
| `string_isomorphism` | G/Main.lean:29 | 1–2 |
| `isomorphism_of_graphs` | G/Main.lean:38 | 3–4 |
| `automorphism_group` | G/Main.lean:46 | 5–6 |
| `coset_intersection` | G/Main.lean:55 | 7–8 |
| `restricted_string_isomorphism` | G/Main.lean:65 | 9–10 |
| `bounded_degree` | G/Main.lean:76 | 11–12 |
| `reducible_problems` | G/Main.lean:99 | 13–14 |
| `code_equivalence` | G/Main.lean:104 | 15–16 |
| `turing_machine_for_graphs` | G/Sanity.lean:224 | 17–26 |
| `turing_machine_for_bounded_degree` | G/Sanity.lean:234 | 27–39 |
| `reducible_functions` | G/Main.lean:90 | 40–45 |
| `inGamma_iff_compositionFactors` | G/Groups/CompositionFactors.lean:13 | 46–55 |
| `GroheNeuenSchweitzer.cameron` | G/Groups/Gamma.lean:156 | 56–57 |
| `order_bounds_in_small_degree` | G/Sanity.lean:25 | 58–64 |
| `isCameron_of_between` | G/Sanity.lean:37 | 65–73 |
| `isCameron_of_giant` | G/Sanity.lean:47 | 74–76 |
| `cameron_of_maroti` | G/Sanity.lean:57 | 77–85 |
| `not_isCameron_bot` | G/Sanity.lean:87 | 86–87 |
| `inGamma_top` | G/Sanity.lean:103 | 88–89 |
| `not_inGamma_alternatingGroup` | G/Sanity.lean:106 | 90–92 |
| `copies_diagonal` | G/Sanity.lean:112 | 93–94 |
| `copies_regular` | G/Sanity.lean:130 | 95–96 |
| `isQuery_triangle` | G/Sanity.lean:167 | 97–98 |
| `hasTrivialHull_repetition` | G/Sanity.lean:178 | 99–100 |
| `not_hasTrivialHull_repetition` | G/Sanity.lean:188 | 101–102 |
| `cookReduces_of_karpReduces` | G/Sanity.lean:194 | 103–105 |
| `two_pow_copies_le` | G/Groups/Chains.lean:247 | 106–110 |
| `Deduction.Admissible.exists_choice` | G/Deduction/SixPins.lean:119 | 111–123 |
| `GiantCase.round` | G/Deduction/Search.lean:181 | 124–140 |
| `GiantCase.exists_pattern` | G/Deduction/Search.lean:242 | 141–155 |
| `exists_base` | G/Configurations/Base/Main.lean:137 | 156–166 |
| `Featureless.isArrays` | G/Configurations/Parts/Main.lean:33 | 167–171 |
| `Featureless.color_map_swap` | G/Configurations/Parts/Main.lean:141 | 172–177 |
| `matching` | G/Matching/Main.lean:96 | 178–198 |
| `deduction` | G/Deduction/Main.lean:92 | 199–227 |
| `Luks.strings` | G/Luks/Main.lean:140 | 228–245 |
| `Luks.matrices` | G/Luks/Matrices.lean:90 | 246–266 |
| `Luks.Running.branching` | G/Luks/OneNode.lean:127 | 267–285 |
| `Luks.Running.at_giant` | G/Luks/OneNode.lean:245 | 286–313 |
| `Computes.recursion` | G/Oracles/Recursion.lean:231 | 314–331 |
| `PrimitiveBound.order` | G/Groups/Tame.lean:93 | 332–337 |
| `Cameron.tame` | G/Groups/Tame.lean:142 | 338–340 |
| `GroheNeuenSchweitzer.tame` | G/Groups/Tame.lean:150 | 341–345 |
| `eventually_sizes` | G/Halving/Recurrence.lean:22 | 346–348 |
| `exists_largeGroups` | G/Halving/Large.lean:46 | 349–358 |
| `Halving.large_first` | G/Halving/LargeFirst.lean:284 | 359–381 |
| `Halving.five_guesses` | G/Halving/Guesses.lean:168 | 382–395 |
| `answers` | G/Halving/Recurrence.lean:107 | 396–402 |
