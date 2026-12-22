# Lean 4 claim-vs-proven audit · Note 000193

**Verdict — the two headline theorems pass.** Lean verifies a specific family of finitely presented word-hyperbolic groups with a central involution killed by every finite image. Those groups are neither residually finite nor sofic. It also verifies the strict one-ninth obstruction on every finite nonempty cover of the stated complex. I found no concrete undisclosed assumption, vacuous premise, proof hole, or counterexample to either theorem.

**Important distinction.** The element ζ vanishes in every finite image of E. The assertion that *every* finite image is trivial concerns a separately constructed infinite hyperbolic group. The note leaves residual finiteness and soficity of the torsion-free quotient Λ open.

| Verification | Result |
|---|---|
| Note sources | 69 Lean files, 8,250 logical lines, all compiled |
| Imported project library | 17 Shared modules, all compiled |
| Isolated statement rebuild | 3 note modules and 4 Shared modules |
| Kernel replay | 16 paper statements and 10 test statements passed. All 23 additional named steps checked. All three deliberately faulty controls rejected. |
| Independent Lean commands | All 49 named exports returned exactly `propext`, `Classical.choice` and `Quot.sound`. |
| Source integrity | All 96 original paths and SHA-256 hashes matched after the audit. |

## Scope and file locations

Audited 2026-12-22 at repository HEAD `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Source locations use these exact roots. Lines are one-based.

- Note root for README, TeX, code and project configuration — `<repo>/notes/000193-non-sofic-hyperbolic-group`
- Lean root for every bare `.lean` path — `<repo>/notes/000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/`
- Sibling index, denoted by `Index/` — `<repo>/notes/000017-index-of-encryption-and-complexity-notes/`
- Audit artifacts — `<audit_root>/megaswarm/000193-non-sofic-hyperbolic-group/results/`

[Full file inventory](files.tsv) gives absolute paths, import lists, build groups, scan results and hashes. [Declaration index](declarations.tsv) gives source spellings and lines, including local helpers. [Export log](Exports.log) records Lean's printed types including implicit binders for the additional steps. The appendix reproduces the 26 main and test signatures and their proposition bodies.

## 1. What is proved

### Group and construction

| Claim in the note | Evidence and exact scope |
|---|---|
| Explicit example, `README.md:7,19,45,50` and `tex/intro.tex:13–23` | `Main.lean:21–30` instantiates `main_theorem` with `E I T` and `ζ I T`. `Statements.lean:17–25,47–55` requires the same group and element throughout. The construction gives a presentation for any valid choices of I and T. It gives no efficient enumeration algorithm. |
| Finite field, page labels and size, `README.md:23,45` | `Construction.lean:23–71,75–107` defines the field, twisted multiplication, cosets and faces. `Complex/Group.lean:16–32,53–59,68–71,83–99` gives the cardinalities, edge cosets and page coordinate. Each edge has one page per field element. The three x and four z coordinates give (2¹⁶)⁷ = 2¹¹² triangles, with injectivity and surjectivity onto triangles proved in `Complex.lean:56–96`. |
| Relations and central extension, `tex/extension.tex:4–20,50–57` | `Construction.lean:113–150` specifies I, T, the indicator and both presented groups. `CentralExtension.lean:29–32,61–65,77–93` proves the relations, centrality and the surjection to Λ with kernel described by g = 1 or g = ζ. `extension` works for every I,T. Exact order two requires the noncollapse argument below. |
| ζ survives in E and E is hyperbolic | `Curvature.lean:64–74` embeds the coefficient group in a group of labels. `CentralExtension.lean:98–114` maps the presentation there and uses injectivity to show ζ ≠ 1. The involution relation alone would only give order dividing two. Lines 117–120 use the finite kernel and `Hyperbolicity.lean:77–87`. Both steps need a spanning tree, with no half-size condition on I. |
| All finite-index subgroups contain ζ, including nonnormal ones | `SoficApproximations.lean:62–75` acts on the finite quotient by the normal core. A fixed point for left multiplication forces the image of ζ to be 1. The core lies inside the original subgroup. [Probes.lean](Probes.lean) lines 8–11 independently specialize the result to the kernel of **every** homomorphism to a finite group. |
| Finite presentation, failure of residual finiteness and of virtual torsion-freeness, `lean/README.md:24–26` | `CentralExtension.lean:46–59` bounds generators and relators by finite types. `Main.lean:39–57` uses the finite-index characterization of residual finiteness and exhibits the same nonidentity torsion element in each finite-index subgroup. The stronger witness implies infinitude since a finite group would have a finite-index trivial subgroup. |
| An infinite hyperbolic group without nontrivial finite quotients, `tex/intro.tex:21` | `Main.lean:59–61` discharges both premises of `exists_no_finite_quotients` in `NoFiniteQuotients.lean:49–75`. The witness is `Amalgam w`. Injectivity of a copy gives infinitude, and killing z in all copies forces every generator to die. See also `NoFiniteQuotients/Amalgam.lean:72–78,120–127`. No theorem of Kapovich–Wise or Ol’shanskii enters as a hypothesis. |

### Geometry and covers

- **Curvature and topology.** `README.md:17,35,50` and `tex/complex.tex:80–81,96–103` are supported by connectedness and dimension in `Complex.lean:99–117`, the link obstruction in `Complex/ShortRelations.lean:16,26` and `Complex.lean:156–180`, and exact girths 8, 6, 6 in `Tests/Girths.lean:94–99`. `link_girths` itself states lower bounds. `Metric/Triangle.lean:190–225` specifies π/4, π/3, π/3. `Metric/Realization.lean:104–148` defines the glued distance using a supremum of differences of functions short on each triangle. `Metric.lean:96–126` and `Main.lean:68–80` prove agreement on triangles, the homeomorphism and local CAT(−1). The existential metric in `TheComplex` is supplemented by `glued_metric_X`.
- **Fundamental group and infinite cover.** `Main.lean:89–101,104–121` proves a surjective contractible covering space, identifies Λ T with the fundamental group at every base point, and proves torsion-freeness and word hyperbolicity. The infinite simplicial cover has contractible realization and hyperbolic skeleton. Every mod-2 triangle cochain there is a coboundary, including each pulled-back lamp pattern. The proof obtains infinitude by contradiction from the finite-cover bound. The mechanism is the presentation in `CentralExtension/FundamentalGroup.lean:62`, straight paths and primitives in `Curvature/Combing.lean:68,129–142`, contraction in `Curvature/Contraction.lean:126`, the action in `Curvature.lean:40–59` and the topological comparison in `Topology.lean:113,140,163`.
- **Every finite nonempty cover.** `tex/intro.tex:25–29` corresponds to `Statements.lean:40–42,58–63`. `Definitions.lean:104–122` demands injectivity on faces and a bijection of incident faces. The map need not be declared surjective. For a connected base, adjacent fibres match, so a single point above the base suffices to obtain a common nonempty sheet set (`TrueCovers/Sheets.lean:44–69` and `TrueCovers.lean:98–101`). The total space may be disconnected. `TrueCovers.lean:42–89,103–116` identifies triangles with closed lifts and the measured errors with actual coboundary mismatches. `Tests/Covers.lean:177–197` proves a compatible simplicial realization for each topological covering map of a finite complex with finite fibres.
- **One eighth.** On the identity cover with zero switches, exactly one eighth of triangles disagree (`CoverCount/UpperBound.lean:24–33`, `TrueCovers.lean:119–130`). [Probes.lean](Probes.lean) lines 28–40 proves the equality directly. This rules out a universal **strictly greater than** one-eighth bound for this example. The exact optimum between 119/1024 and 1/8 is not determined here.

### Why the count rules out soficity

The code argument in `README.md:25–29,35,39,43` is quantitative. For N lifts, let M count nonclosing boundaries, D count mismatches, and d denote the code dimension.

1. `VertexCount/LocalCode.lean:18,32–39` uses polynomial degree strictly below 2¹⁵ and extends local functions by zero. `VertexCount.lean:17–46` proves self-duality and the local lower bounds from independent monomials. See `VertexCount/Monomials.lean:62–69,115–119` and `Index/lean/shared/Shared/Algebra/Codes/BCH.lean:81`. The three bounds are 251/1024, 254/1024 and 254/1024.
2. `CoverCount/Lines.lean:21–37,71–78` defines the lines and their self-dual codes. `CoverCount/LowerBound.lean:74–115` charges only the last pair of edge types for failed closure. The inequality for three self-dual subspaces in `CoverCount/LinearAlgebra.lean:18–34` yields **2d ≥ 247N/1024 − M**. On a true cover d is therefore at least 247/256 of the number of initially lit triangles.
3. Interpolation on the half-field grid makes restriction to the lit set injective. The product of two codewords sums to zero along every line, so switches preserve the weighted sum. Vanishing on the D errors places a codeword in the radical of the restricted pairing. `CoverCount/UpperBound.lean:35–47,61–77` and `CoverCount/LinearAlgebra.lean:38–51` give **2d ≤ N/8 + D**. Thus **119N ≤ 1024(M + D)** (`CoverCount.lean:21–29,47–48`). For a true nonempty cover M = 0 and 119 × 9 = 1071 > 1024.
4. `SoficApproximations/Pairs.lean:63,88,112` and `SoficApproximations.lean:20–48` convert a nearly fixed-point-free approximate involution into paired sheets. The bound on the **union** U of the two error sets is 99U ≤ 5N. Even counting overlap twice gives M + D ≤ 2U ≤ 10N/99, too small for positive N. Lines 51–56 use inversion to reconcile composition order with `tex/sofic.tex:6–12,32–34`.
5. The finite test set includes 1, ζ, all edge generators and the two-edge products. At tolerance 1/600, at most three discrepancies give tolerance 1/200 for each relation. The proof accounts for σ(1) via approximate idempotence. Proposition 7.1 then forces more than 1/200 of the points fixed by σ(ζ), contradicting the 1/600 upper bound for ζ ≠ 1 (`SoficApproximations.lean:77–116`, `tex/sofic.tex:37–42`). There is no appeal to stability of approximate actions.

## 2. Assumptions, definitions and disclosure

**No `SOUNDNESS.md` exists anywhere in this note.** The disclosures are in `lean/README.md:3,18,41–62`, `tex/formal.tex:3–5` and the shared checking instructions at `Index/lean/README.md:80–101`. Their description of the assumptions matches the audited results. “Assumes nothing” means the existential conclusions require no added mathematical hypothesis. Lean's usual axioms and the correctness of the implementation remain part of the trust base.

- **Logic and dependencies.** `lean/project.json:2–9` designates Definitions, Construction and Statements for isolated checking. The only direct Shared import of these modules is `Shared.Algebra.Fields.Defs` (`Construction.lean:1–2`). Its lines 12–16 in `Index/lean/shared/Shared/Algebra/Fields/Defs.lean` give classical finite-field instances and a cardinality lemma. The isolated rebuild also imports three earlier library modules. The proofs use further Shared results. All 17 imported Shared sources were included in the scan and build. The audit takes the Lean kernel, toolchain, Mathlib and package binaries from the local cache as given. It does not authenticate or recompile Mathlib from source.
- **Parameters.** `IsHalf` means exactly 2¹⁵ elements of the field of size 2¹⁶. `IsSpanningTree` means a tree on the full vertex type whose edges lie in the skeleton (`Construction.lean:113–115`). `Complex.lean:119–121` constructs the first by finite subset selection and the second from connectedness. The universal implications about E and X have witnesses. The definition of ζ in `Construction.lean:149–150` is just a generator.
- **Models.** `Definitions.lean:22–39` uses a finite generating set, a connected Cayley graph and the four-point inequality. Soficity quantifies over every finite F and every real ε > 0, requires n > 0, measures Hamming counts against εn, and separately bounds fixed points of nonidentity elements. Products need not belong to F. This matches `tex/intro.tex:5–9`. The quantification over `Type` suffices for the explicit witnesses. No cryptographic security claim, oracle, signature idealization, computational hardness assumption, resource-bounded attacker or probabilistic model is involved.
- **Geometry.** `Definitions.lean:46–70,83–100` uses geodesics, comparison with marked triangles in the upper half-plane, balls of positive radius in the induced metric, and a homeomorphism from the realization. `Tests/CAT.lean:30,68–91` supplies comparisons and positive and negative examples. `Definitions.lean:110–122` represents cochains by total functions on finite subsets. Evaluation uses only actual triangles and their three edges. On infinite covers the conclusion is equality with the empty mismatch set, avoiding the ambiguity of `Set.ncard` on infinite sets.
- **Definition tests.** `lean/README.md:43` and `Statements.lean:117–169` cover slim triangles, generator independence, finite-rank free groups and ℤ², amplification and the ultraproduct formulation of soficity, residual finiteness implying soficity, and the discrete counting-measure Følner condition implying soficity. The last statement assumes `(maxFoelner Γ (.count : MeasureTheory.Measure Γ)).NeBot`. `Tests/Sofic.lean:108–124,200–249` adds ℚ/ℤ and handles zero-sized factors in the reverse ultraproduct implication by finding a positive size when required. `Tests/Sphere.lean:17–21,85–129` proves that a coboundary cannot satisfy the positive distance condition and checks the tetrahedral sphere’s persistent light, connectedness and dimension. The claim that the sphere lacks the specified local curvature is explicitly excluded from the formal proof.
- **Limits and context.** `README.md:5,9,15,33–37,45` gives motivation about matrices, random presentations, earlier examples, surfaces and angles. The informal double-cover illustration concerns a connected double cover (`tex/idea.tex:5`). Historical priority, independence of discovery and results attributed to other authors are outside this local proof audit. `lean/README.md:43–56` identifies the omitted surface and polygon comparisons, small-field experiments, Remark 3.2, triangle-of-groups description, octahedral map and Section 9 remarks. It describes the replacement for general Cartan–Hadamard. The formalization proves the needed conclusions separately. The note leaves the two questions about Λ and the hyperlinearity of E unresolved (`tex/intro.tex:29`, `tex/related.tex:17–20`).

## 3. Gap and counterexample checks

**No verified defect in the claimed results.** The following checks delimit what would fail if the statements were strengthened.

- `DimensionCount` permits an empty J (`Statements.lean:95–101`). Its weak inequality then says 0 ≤ 0. The paper uses nonempty J for the strict consequence (`tex/count.tex:4–8`). Lean supplies positivity at `TrueCovers.lean:99–101,110–116` and `SoficApproximations.lean:45–48`. [Arithmetic.lean](Arithmetic.lean) lines 5–15 proves both arithmetic steps and gives the zero-size counterexample to dropping positivity.
- [Probes.lean](Probes.lean) lines 43–48 constructs permutations on one point satisfying all the displayed approximate-action relations exactly. They fix every point. Thus “cannot imitate” in `README.md:7,43` must include separation. The example meets Proposition 7.1 and fails the sofic separation requirement. It is no counterexample to the stated theorem.
- The identity-cover example refutes only a strict 1/8 strengthening, as the note itself says. The script's q = 4 solution uses `I = {0,1}` (`code/small_fields.py:60–81`). The construction in Lean fixes q = 65,536.
- **Simplification tested.** The one-line implication `fun r => h (residually_finite_groups_are_sofic Γ r)` in `Probes.lean:14–15` derives failure of residual finiteness from nonsoficity. This alternative imports the test suite. It does not recover the specific involution or finite-index subgroup result. `Main.lean:41–42` already proves this corollary directly. I found no drastic simplification of the central construction or the dimension argument. `Probes.lean:18–25` combines all the headline properties with the explicit finite-image formulation.

## 4. Execution record

The initial `lake env lean HyperbolicNonsofic/Main.lean` in `results/paper/lean` failed during dependency acquisition ([lake.log](lake.log)). The source note was never used as a build directory.

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
status=1
```

[unpack.py](unpack.py) selected 8,908 local archives tagged `d13f23b723b8a846827a245b89c10fc7d3f11612`, matching `Index/lake-manifest.json:4–11` and `Index/lean/README.md:82–87`. Lean's `leantar` extracted them under `results/deps`. The project checker targets Linux. On this Mac the original resource-limit call raised `ValueError: current limit exceeds maximum limit`. In the copied harness I skipped that call on Darwin and retained its isolated build folder. [checker.diff](checker.diff) shows both edits. Lean sources, compiler options and `Index/lean/tools/Replay.lean` were unchanged. The copied project's `lean` directory and the imported shared sources were byte-compared to the originals.

Run these commands from this report's directory with the saved dependencies. The scripts select Lean 4.34.1 via the copied toolchain or `ELAN_TOOLCHAIN`. The offline Lake wrapper uses a minimal local package with the already compiled modules on `LEAN_PATH`.

```sh
export SRC='<repo>/notes/000193-non-sofic-hyperbolic-group'
MATHLIB="$PWD/deps" python3 -B inventory.py
bash runcheck.sh
bash lake-env.sh ../000193-non-sofic-hyperbolic-group/lean/HyperbolicNonsofic/Main.lean
bash lean-env.sh Exports.lean
bash lean-env.sh Probes.lean
bash lean-env.sh Arithmetic.lean
python3 -B "$SRC/code/small_fields.py"
python3 -B validate.py
```

[Inventory](inventory.log) found zero code hits for `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `partial`, unsafe declarations, or the other tokens in the recorded expression. There were no existing `#print axioms` commands. [Exports.lean](Exports.lean) added them externally along with `#check @…` for every entry in `lean/project.json:18–54,68–86`. The final run passed after fixing an unsupported formatting option in the audit file. [Warnings](warnings.log) contain 12 simplex API deprecations and one simp attribute warning at `SoficApproximations/Pairs.lean:102`. These concern maintenance.

The full [checker output](check.log) records the build at lines 1–97, controls at 98–99 and 119, tests at 100–118, and paper results at 120–155. `PASS` requires the theorem to have its own named statement. `PROOF-ONLY` checks a lemma with its statement beside the proof. The number of replayed declarations is incremental, so zero can mean that an earlier proof already required that declaration. The harness also gathers other theorems in the loaded project modules (`Index/lean/tools/Replay.lean:277–326,347–356`). Its use of unsafe implementation code to read compiled objects belongs to the external checker. The note itself has no such declarations.

Selected output follows in execution order.

```text
built 86 of 86 modules
built 7 of 7 modules
TRUSTED 3 files, 447 lines
LIBRARY 4 files, 253 lines
CONTROL the theorem restated as True was rejected
CONTROL the wrong proof was rejected
AXIOMS propext Classical.choice Quot.sound
DONE bad=0
GROUP tests 78d8474d11ccb948 passed
CONTROL the ill-typed definition was rejected
PASS HyperbolicNonsofic.main_theorem : HyperbolicNonsofic.MainTheorem (882 declarations replayed)
PASS HyperbolicNonsofic.neither_residually_finite_nor_sofic : HyperbolicNonsofic.NeitherResiduallyFiniteNorSofic (15 declarations replayed)
PASS HyperbolicNonsofic.no_finite_quotients : HyperbolicNonsofic.NoFiniteQuotients (168 declarations replayed)
PASS HyperbolicNonsofic.covers_theorem : HyperbolicNonsofic.CoversTheorem (487 declarations replayed)
AXIOMS propext Classical.choice Quot.sound
DONE bad=0
GROUP paper d8e1a02725ab91a6 passed
```

Direct Lean output from [Exports.log](Exports.log), [Probes.log](Probes.log) and [arithmetic.log](arithmetic.log) follows.

```text
HyperbolicNonsofic.main_theorem : HyperbolicNonsofic.MainTheorem
'HyperbolicNonsofic.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
HyperbolicNonsofic.neither_residually_finite_nor_sofic : HyperbolicNonsofic.NeitherResiduallyFiniteNorSofic
'HyperbolicNonsofic.neither_residually_finite_nor_sofic' depends on axioms: [propext, Classical.choice, Quot.sound]
HyperbolicNonsofic.no_finite_quotients : HyperbolicNonsofic.NoFiniteQuotients
'HyperbolicNonsofic.no_finite_quotients' depends on axioms: [propext, Classical.choice, Quot.sound]
HyperbolicNonsofic.covers_theorem : HyperbolicNonsofic.CoversTheorem
'HyperbolicNonsofic.covers_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.explicit_finite_images' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.via_sofic' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.headline' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.base_eighth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.trivial_action' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.incompatibility' depends on axioms: [propext, Quot.sound]
'Audit.strict_ninth' depends on axioms: [propext, Quot.sound]
```

The small-field program implements bit-vector elimination and computes illustrated dimensions (`code/small_fields.py:7–57,84–93`). It reproduced `code/README.md:10–19` exactly. These are experimental checks only, as disclosed at `code/README.md:3–5`. The figure generator writes to the note's figure and TeX paths (`code/README.md:21`) and was not run. There is no `check.sh` in this note.

```text
girth   q  bar  triangles  dim L_v  code angle
    6   4   no         64        8       45.00
    6  16   no       4096      512       45.00
    6  64   no     262144    32768       45.00
    6   4  yes         64       10       56.25
    6  16  yes       4096      784       68.91
    6  64  yes     262144    57472       78.93
    8   4  yes        256       28       39.38
    8  16  yes      65536    10514       57.76
For q = 4, phi is a coboundary on X: True
```

[validate.py](validate.py) checked the saved logs against the original source tree.

```text
Source <repo>/notes/000193-non-sofic-hyperbolic-group HEAD a9d52cd52f439085d5bcb306a8c318cd258878e9
96 source paths and SHA-256 hashes unchanged
PASS 26 matched project.json
PROOF-ONLY 23 matched project.json
49 individual #print axioms results match exactly {propext, Classical.choice, Quot.sound}
86 distinct built modules, two successful replay groups, three controls rejected
check exit 0
Exports exit 0
Probes exit 0
arithmetic exit 0
lake-offline exit 0
small_fields.log matches code/README.md lines 10-19 exactly after de-indenting
```

## Appendix · Exported theorems and exact hypotheses

### Paper

| Lean theorem under `HyperbolicNonsofic` | Proof starts at | Proposition in `Statements.lean` |
|---|---|---|
| `main_theorem` | `Main.lean:28` | `MainTheorem` 25 |
| `neither_residually_finite_nor_sofic` | `Main.lean:53` | `NeitherResiduallyFiniteNorSofic` 29–31 |
| `no_finite_quotients` | `Main.lean:59` | `NoFiniteQuotients` 35–36 |
| `covers_theorem` | `Main.lean:82` | `CoversTheorem` 40–42 |
| `choices_exist` | `Complex.lean:119` | `ChoicesExist` 47 |
| `the_group` | `Main.lean:21` | `TheGroup` 50 |
| `the_group_is_not_residually_finite` | `Main.lean:49` | `TheGroupIsNotResiduallyFinite` 53–55 |
| `the_complex` | `Main.lean:79` | `TheComplex` 58–60 |
| `nearly_sharp` | `TrueCovers.lean:119` | `NearlySharp` 63 |
| `link_girths` | `Complex.lean:180` | `LinkGirths` 66 |
| `aspherical` | `Main.lean:89` | `Aspherical` 70–71 |
| `fundamental_group` | `Main.lean:97` | `TheFundamentalGroup` 74–76 |
| `extension` | `CentralExtension.lean:77` | `Extension` 80–81 |
| `lamps_go_out_at_infinity` | `Main.lean:104` | `LampsGoOutAtInfinity` 86–90 |
| `dimension_count` | `CoverCount.lean:47` | `DimensionCount` 95–101 |
| `approximate_actions` | `SoficApproximations.lean:51` | `ApproximateActions` 106–111 |

### Definition tests

| Lean theorem under `HyperbolicNonsofic` | Proof starts at | Proposition in `Statements.lean` |
|---|---|---|
| `hyperbolic_iff_slim_triangles` | `Tests/Hyperbolic.lean:15` | `HyperbolicIffSlimTriangles` 117–121 |
| `hyperbolic_for_all_generators` | `Tests/Hyperbolic.lean:31` | `HyperbolicForAllGenerators` 124–126 |
| `hyperbolic_examples` | `Tests/Hyperbolic.lean:146` | `HyperbolicExamples` 129–130 |
| `sofic_amplification` | `Tests/Sofic.lean:136` | `SoficAmplification` 134–138 |
| `sofic_iff_ultraproduct` | `Tests/Sofic.lean:200` | `SoficIffUltraproduct` 143–147 |
| `residually_finite_groups_are_sofic` | `Tests/Sofic.lean:30` | `ResiduallyFiniteGroupsAreSofic` 149 |
| `amenable_groups_are_sofic` | `Tests/Sofic.lean:75` | `AmenableGroupsAreSofic` 152–154 |
| `comparison_triangles_exist` | `Tests/CAT.lean:71` | `ComparisonTrianglesExist` 157–158 |
| `cat_minus_one_examples` | `Tests/CAT.lean:91` | `CATMinusOneExamples` 161 |
| `finite_covers_are_simplicial` | `Tests/Covers.lean:188` | `FiniteCoversAreSimplicial` 165–169 |

### Additional named proof steps

These are the 23 `PROOF-ONLY` entries. Each row points to its declaration and its fully qualified Lean output in [Exports.log](Exports.log), including the axiom check.

| Name under `HyperbolicNonsofic` | Source | Log lines |
|---|---|---|
| `mem_vertexGroup` | `Complex/Subgroups.lean:77` | 33–35 |
| `edgeGroups_generate` | `Complex/Subgroups.lean:88` | 36–38 |
| `edge_eq_edge_iff_ends` | `Complex.lean:56` | 39–43 |
| `triangle_injective` | `Complex.lean:73` | 44–45 |
| `glued_metric_X` | `Main.lean:68` | 46–55 |
| `E.orderOf_ζ` | `CentralExtension.lean:114` | 56–58 |
| `E.wordHyperbolic` | `CentralExtension.lean:117` | 59–61 |
| `dual_RS` | `VertexCount.lean:17` | 62–63 |
| `finrank_localCode` | `VertexCount.lean:45` | 64–67 |
| `dim_pairs` | `CoverCount/LowerBound.lean:97` | 68–76 |
| `euler_inequality` | `CoverCount/LinearAlgebra.lean:18` | 77–80 |
| `code_is_large` | `CoverCount/LowerBound.lean:110` | 81–87 |
| `eq_zero_of_vanishes_on_lit` | `CoverCount/UpperBound.lean:42` | 88–93 |
| `code_is_small` | `CoverCount/UpperBound.lean:77` | 94–99 |
| `TriangleComplex.NegativelyCurved.locallyCATMinusOne` | `Metric.lean:115` | 100–105 |
| `wordHyperbolic_of_action` | `Hyperbolicity.lean:37` | 106–114 |
| `exists_no_finite_quotients` | `NoFiniteQuotients.lean:49` | 115–120 |
| `sofic_not_residuallyFinite` | `Tests/Sofic.lean:108` | 141–143 |
| `dist_rightTriangle` | `Tests/CAT.lean:68` | 144–148 |
| `coboundary_not_far` | `Tests/Sphere.lean:17` | 149–152 |
| `sphere_example` | `Tests/Sphere.lean:90` | 153–156 |
| `sphere_keeps_its_light` | `Tests/Sphere.lean:85` | 157–161 |
| `egirth_link` | `Tests/Girths.lean:94` | 162–164 |

### Exact source signatures and propositions

Each theorem below is in the namespace `HyperbolicNonsofic`. The ranges above identify the corresponding source lines. The proposition bodies retain the original binder order and Lean notation.

```lean
theorem main_theorem : MainTheorem
theorem neither_residually_finite_nor_sofic : NeitherResiduallyFiniteNorSofic
theorem no_finite_quotients : NoFiniteQuotients
theorem covers_theorem : CoversTheorem
theorem choices_exist : ChoicesExist
theorem the_group : TheGroup
theorem the_group_is_not_residually_finite : TheGroupIsNotResiduallyFinite
theorem the_complex : TheComplex
theorem nearly_sharp : NearlySharp
theorem link_girths : LinkGirths
theorem aspherical : Aspherical
theorem fundamental_group : TheFundamentalGroup
theorem extension : Extension
theorem lamps_go_out_at_infinity : LampsGoOutAtInfinity
theorem dimension_count : DimensionCount
theorem approximate_actions : ApproximateActions
theorem hyperbolic_iff_slim_triangles : HyperbolicIffSlimTriangles
theorem hyperbolic_for_all_generators : HyperbolicForAllGenerators
theorem hyperbolic_examples : HyperbolicExamples
theorem sofic_amplification : SoficAmplification
theorem sofic_iff_ultraproduct : SoficIffUltraproduct
theorem residually_finite_groups_are_sofic : ResiduallyFiniteGroupsAreSofic
theorem amenable_groups_are_sofic : AmenableGroupsAreSofic
theorem comparison_triangles_exist : ComparisonTrianglesExist
theorem cat_minus_one_examples : CATMinusOneExamples
theorem finite_covers_are_simplicial : FiniteCoversAreSimplicial
```

```lean
structure IsCounterexample (Γ : Type) [Group Γ] (ζ : Γ) : Prop where
  hyperbolic : WordHyperbolic Γ
  central : ζ ∈ Subgroup.center Γ
  order_two : orderOf ζ = 2
  mem_of_finiteIndex : ∀ H : Subgroup Γ, H.FiniteIndex → ζ ∈ H
  not_sofic : ¬ Sofic Γ

def MainTheorem : Prop := ∃ (Γ : Type) (_ : Group Γ) (ζ : Γ), IsCounterexample Γ ζ

def NeitherResiduallyFiniteNorSofic : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), WordHyperbolic Γ ∧ ¬ Group.ResiduallyFinite Γ ∧ ¬ Sofic Γ ∧
    Group.IsFinitelyPresented Γ ∧ ∀ H : Subgroup Γ, H.FiniteIndex → ¬ TorsionFree H

def NoFiniteQuotients : Prop :=
  ∃ (Γ : Type) (_ : Group Γ), WordHyperbolic Γ ∧ Infinite Γ ∧ ∀ (F : Type) [Group F] [Finite F] (f : Γ →* F), f = 1

def CoversTheorem : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (X : AbstractSimplicialComplex V) (φ : Finset V → ZMod 2),
    X.skeleton.Connected ∧ X.HasDimension 2 ∧ X.HasLocallyCATMinusOneMetric ∧ X.FarFromCoboundariesOnCovers φ (1 / 9)


def ChoicesExist : Prop := (∃ I, IsHalf I) ∧ ∃ T, IsSpanningTree T

def TheGroup : Prop := ∀ I T, IsHalf I → IsSpanningTree T → IsCounterexample (E I T) (ζ I T)

def TheGroupIsNotResiduallyFinite : Prop :=
  ∀ I T, IsHalf I → IsSpanningTree T → ¬ Group.ResiduallyFinite (E I T) ∧
    Group.IsFinitelyPresented (E I T) ∧ ∀ H : Subgroup (E I T), H.FiniteIndex → ¬ TorsionFree H

def TheComplex : Prop :=
  X.triangles.ncard = 2 ^ 112 ∧ X.skeleton.Connected ∧ X.HasDimension 2 ∧ X.HasLocallyCATMinusOneMetric ∧
    ∀ I, IsHalf I → X.FarFromCoboundariesOnCovers (cochain I) (1 / 9)

def NearlySharp : Prop := ∀ I, IsHalf I → ¬ X.FarFromCoboundariesOnCovers (cochain I) (1 / 8)

def LinkGirths : Prop := ∀ v, 6 ≤ (X.link v).egirth ∧ (v.type = 0 → 8 ≤ (X.link v).egirth)

def Aspherical : Prop :=
  ∃ (M : Type) (_ : TopologicalSpace M) (p : M → X.realization), IsCoveringMap p ∧ p.Surjective ∧ ContractibleSpace M

def TheFundamentalGroup : Prop :=
  ∀ T, IsSpanningTree T →
    (∀ x, Nonempty (Λ T ≃* FundamentalGroup X.realization x)) ∧ TorsionFree (Λ T) ∧ WordHyperbolic (Λ T)

def Extension : Prop :=
  ∀ I T, ∃ f : E I T →* Λ T, (∀ e, f (.of (.γ e)) = .of e) ∧ Function.Surjective f ∧ ∀ g, f g = 1 ↔ g = 1 ∨ g = ζ I T

def LampsGoOutAtInfinity : Prop :=
  ∃ (W : Type) (_ : DecidableEq W) (Y : AbstractSimplicialComplex W) (p : W → Vertex)
    (f : Y.realization → X.realization), Infinite W ∧ Y.IsCover X p ∧
    (∀ y v, (f y).val v = ∑ᶠ w, if p w = v then y.val w else 0) ∧ IsCoveringMap f ∧ ContractibleSpace Y.realization ∧
    IsHyperbolic Y.skeleton ∧ (∀ ψ, ∃ β, Y.mismatches id ψ β = ∅) ∧ ∀ I, ∃ β, Y.mismatches p (cochain I) β = ∅

def DimensionCount : Prop :=
  ∀ I, IsHalf I → ∀ (J : Type) [Fintype J] [DecidableEq J] (p : Edge → Equiv.Perm J) (β : Edge → J → ZMod 2),
    let N := Fintype.card G * Fintype.card J
    let M := ∑ g, #{j | p (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ j}
    let D := ∑ g, #{j | β (edge g 0) j + β (edge g 1) (p (edge g 0) j) +
      β (edge g 2) (p (edge g 1) (p (edge g 0) j)) ≠ φ I g}
    119 * N ≤ 1024 * (M + D)

def ApproximateActions : Prop :=
  ∀ I, IsHalf I → ∀ (W : Type) [Fintype W] [DecidableEq W] [Nonempty W] (τ : Equiv.Perm W) (σ : Edge → Equiv.Perm W),
    let Close (a b : Equiv.Perm W) : Prop := 200 * hammingDist ⇑a ⇑b ≤ Fintype.card W
    Close (τ ^ 2) 1 → (∀ e, Close (τ * σ e) (σ e * τ)) →
    (∀ g, Close (σ (edge g 0) * σ (edge g 1) * σ (edge g 2)) (τ ^ (φ I g).val)) →
    Fintype.card W < 200 * #{w | τ w = w}


def HyperbolicIffSlimTriangles : Prop :=
  ∀ (V : Type) (H : SimpleGraph V), H.Connected → (IsHyperbolic H ↔
    ∃ δ : ℕ, ∀ x y z (a : H.Walk x y) (b : H.Walk y z) (c : H.Walk z x),
      a.length = H.dist x y → b.length = H.dist y z → c.length = H.dist z x →
      ∀ v ∈ a.support, ∃ w ∈ b.support ++ c.support, H.dist v w ≤ δ)

def HyperbolicForAllGenerators : Prop :=
  ∀ (Γ : Type) [Group Γ], WordHyperbolic Γ →
    ∀ S : Finset Γ, Subgroup.closure (S : Set Γ) = ⊤ → IsHyperbolic (.mulCayley (S : Set Γ))

def HyperbolicExamples : Prop :=
  (∀ n, WordHyperbolic (FreeGroup (Fin n))) ∧ ¬ WordHyperbolic (Multiplicative (ℤ × ℤ))

def SoficAmplification : Prop :=
  ∀ (Γ : Type) [Group Γ],
    (∀ F : Finset Γ, ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ (n : ℕ) (σ : Γ → Equiv.Perm (Fin n)), 0 < n ∧
      (∀ g ∈ F, ∀ h ∈ F, hammingDist ⇑(σ g * σ h) ⇑(σ (g * h)) ≤ ε * n) ∧
      (∀ g ∈ F, g ≠ 1 → c * n ≤ #{w | σ g w ≠ w})) → Sofic Γ

def SoficIffUltraproduct : Prop :=
  ∀ (Γ : Type) [Group Γ], Sofic Γ ↔
    ∃ (ι : Type) (U : Ultrafilter ι) (n : ι → ℕ) (N : Subgroup (∀ i, Equiv.Perm (Fin (n i)))) (_ : N.Normal),
      (∀ σ, σ ∈ N ↔ Filter.Tendsto (fun i => (hammingDist ⇑(σ i) id / n i : ℝ)) U (nhds 0)) ∧
      ∃ f : Γ →* (∀ i, Equiv.Perm (Fin (n i))) ⧸ N, Function.Injective f

def ResiduallyFiniteGroupsAreSofic : Prop := ∀ (Γ : Type) [Group Γ], Group.ResiduallyFinite Γ → Sofic Γ

def AmenableGroupsAreSofic : Prop :=
  ∀ (Γ : Type) [Group Γ] [MeasurableSpace Γ] [DiscreteMeasurableSpace Γ],
    (maxFoelner Γ (.count : MeasureTheory.Measure Γ)).NeBot → Sofic Γ

def ComparisonTrianglesExist : Prop :=
  ∀ (M : Type) [MetricSpace M] (Δ : MarkedTriangle M), ∃ Δ', Δ.IsComparison Δ'

def CATMinusOneExamples : Prop := CATMinusOne UpperHalfPlane ∧ ¬ LocallyCATMinusOne ℂ

def FiniteCoversAreSimplicial : Prop :=
  ∀ (V M : Type) [Fintype V] [DecidableEq V] [TopologicalSpace M] (B : AbstractSimplicialComplex V)
    (f : M → B.realization), IsCoveringMap f → (∀ x, (f ⁻¹' {x}).Finite) →
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (Y : AbstractSimplicialComplex W) (p : W → V)
      (e : Y.realization ≃ₜ M), Y.IsCover B p ∧ ∀ y v, (f (e y)).val v = ∑ w with p w = v, y.val w

```
