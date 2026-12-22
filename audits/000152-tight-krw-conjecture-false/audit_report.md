# Lean 4 claim-vs-proven audit · 000152

**Verdict — the tight KRW refutation checks out.** The proof gives one nonconstant total inner function for each qualifying arity, working for **all** outer functions at that arity. It works separately for depth and log size. I found no verified undisclosed gap, added axiom, vacuous witness, or counterexample to the stated exports.

The broader logarithmic claim has two different outcomes. For partial inner functions Lean proves a refutation for every constant. For total functions it proves an implication to coNP ⊆ NP/poly and PH = Σ₃ᴾ. Neither a collapse nor a separation of complexity classes follows unconditionally here.

**Verification summary.** Lean 4.34.1 compiled all 74 note files and 152 shared modules. The 22 main propositions matched their expanded types, and all 56 named results used exactly the three standard axioms. The broader scan covered 1,805 KRW and 6,482 Shared declaration entries, including generated declarations. Kernel replay covered 8,243 unique names across both groups and skipped 71 unsafe or partial entries, zero of them theorems. The source directory remained clean.

## Scope and evidence

- The source root is `<repo>/notes/000152-tight-krw-conjecture-false`. Paths starting with `lean/`, `tex/`, and `README.md` are relative to it. Within the discussion below, `K/` abbreviates `lean/KRW/`.
- `S/` abbreviates `<repo>/notes/000017-index-of-encryption-and-complexity-notes/lean/shared/Shared/`. The common project's root is `<repo>/notes/000017-index-of-encryption-and-complexity-notes`.
- The audit output root is `<audit_root>/megaswarm/000152-tight-krw-conjecture-false/results`. The note was read in place. All compilation and generated files were confined to this output tree.
- There is **no SOUNDNESS.md** in the note. The relevant disclosure is in `lean/README.md:3–11,38–55`, supplemented by `README.md:29–33,45–56` and `K/Steps.lean:6–11`. The claims about open questions and prior literature below describe the note's scope. This audit tests the supplied formalization and its relation to the text, without a priority or literature review.
- [Source inventory](inventory.tsv) records paths, SHA-256 hashes, line counts, headings and declaration locations for every Lean source. [Dependency closure](dependencies.json) records the local imports. The project lists three trusted statement modules at `lean/project.json:5–9`, the 22 headline and intermediate exports at lines 19–42, and 34 additional checks at lines 43–78. They all enter via `lean/KRW.lean:1–6`. I compiled the three definition and statement modules too.

## 1. What the proofs establish

### Claims in the two READMEs

| Claim and source | What Lean establishes |
|---|---|
| Depth is measured with binary AND and OR and free negations. The conjectured sum is approximate. `README.md:5–9`, `tex/intro.tex:37–48` | `K/Definitions.lean:28–54,91–97` and `S/Complexity/Definitions/Formula.lean:9–41` use De Morgan trees and independent input blocks. `K/Sanity.lean:23–28,53–85` proves the ordinary total formulation equivalent and bounds the composition between the maximum and sum for a total nonconstant outer and nonconstant possibly partial inner. |
| Every outer is almost free on a suitable inner. `README.md:11,33`, `tex/intro.tex:39–44` | `K/Statements.lean:20–22`, `K/Tight.lean:31–52`. For each measure and ε > 0 there are arbitrarily large m with **one** nonconstant g on exactly 2^m bits and cost increase at most εm for **every** m-bit f, including constants. The sequence may depend on the measure and ε. Taking ε tending to zero along increasing witnesses justifies “vanishing fraction.” No explicit family or all-large-m guarantee is needed. |
| Typical f has cost about m. Even random and hardest f can add too little. `README.md:11,45,49`, `tex/intro.tex:50–54` | `K/Formulas/Counting.lean:65–100`, `K/Tight.lean:60–89`. The probability is uniform over truth tables. The absolute-error claim is eventual. The shortfall holds for infinitely many m for the same g for a fraction ≥ 1 − 2⁻ᵐ and for every maximizer. Lean allows 0 ≤ c < α and any real c′, covering the paper's α ≤ 1 and c′ ≥ 0. Every loss c log₂(mn) + C with c < 1 fails. |
| Puzzle, nested matrix identity and parallel evaluation. `README.md:15–25`, `tex/scheme.tex:19–32` | `K/Encryption/Scheme.lean:14–39`, `K/Encryption/Nesting.lean:33–44,111–148`, `K/Encryption/Evaluation.lean:107–152`. Over F₂ the compatible dimensions and projections are constructed. For m ≥ 2 and t ≥ m·2ᵘ the partial-composition bound is max of opening cost and 2m, plus O(log m log t). This is an upper bound on formula cost. |
| Attack cost, inversion and towers. `README.md:29–33`, `lean/README.md:11,29–34` | `K/Steps.lean:59–115`. The comparator is a **single Boolean output** bU⁻¹y for a unit upper triangular U of dimension 2ᵘ. Opening and successful prediction satisfy additive bounds relative to this cost. `K/Sanity.lean:207–212` and `K/Inversion/Step.lean:85` give 2u ≤ Δ ≤ 2u² + 4u + 1. The tower result is M(f) ≤ Δ under the height and dimension bounds below. No superlinear lower bound on Δ alone is asserted. |
| Invalid strings, local checks, parity and long inputs. `README.md:35–41`, `tex/chain.tex:16–40,94–99` | `K/Definitions.lean:133–165` makes invalid chains false. `K/Chains/Basic.lean:40–61,79–98,114–133` proves consistency semantics, nonconstancy for N ≥ 1, input length and a check of depth ≤ log N + 15 log t for 2 ≤ t and l ≤ t. `K/Sanity.lean:183–188` gives exact parity costs on 2ᵏ inputs. For chains the size lower bound needs the explicit Δ premise. `K/Chains/UpperBound.lean:43–60,84–97` drops monomials touching failed checks and proves the total composition bound on every input. |
| Any logarithmic loss. `README.md:50,56`, `tex/intro.tex:58–66` | `K/Statements.lean:39–45` and `K/Logarithmic.lean:20–28,49–51` prove the partial refutation and the total implication for every real c, separately for both measures. `K/Sanity.lean:117–145` absorbs an additive constant and a large-arity cutoff when c ≥ 0. Its second conclusion can increase the coefficient. The first keeps the coefficient and changes the additive constant. |
| Open readings, random inner functions and P ⊄ NC¹. `README.md:9,51–54`, `tex/remains.tex:3–27` | `K/Definitions.lean:126–129`, `K/Statements.lean:75–82`, `K/Separation.lean:17–60`. Weak KRW or a total bound with any natural log exponent, including 2, implies P ⊄ nonuniform NC¹. Weak KRW quantifies over nonconstant f and n ≥ 2 and asks for some g. No conclusion on a random g or almost all pairs is formalized. The open-status assertions are contextual. |
| Elementary and explicit examples. `README.md:56`, `tex/elementary.tex:5–9,88–95` | `K/Elementary/Monotone.lean:81–127` gives an eventual monotone g with full-binary size Ω(n²/log n), monotone composition depth and strong protocol cost ≤ 3 log n + O(1), yielding the c < 1/2 result. `K/Elementary/Explicit.lean:191–212` gives a polynomial-time family on 3k² bits with size Ω(k³/log k) and composition depth ≤ 5 log k + O(1). The paper's c < 1/4 consequence follows by taking logs and using log size ≤ depth. The explicit example is weaker than Theorem 1.1. |

### Why the headline result does not assume security

1. Padding preserves both costs and nonconstancy (`K/Tight.lean:21–28`). Negating the infinitely-often statement supplies eventual gains on every short g. Restricting to log n ≤ min(ε,1)m yields `EveryInner M .total` (lines 33–47).
2. `K/Towers/Deep.lean:15–20` converts those gains to `Secure M (3/4)`. `K/Towers/CookMertz.lean:121–136` supplies an oblivious program with at most k^(10k) nodes, and `K/Inversion/Paths.lean:28` with `K/Towers/OneInversion.lean:17–23,40` connects its cost to Δ. `Secure` means every fixed multiple of m is eventually bounded by Δ at u = ⌈m^θ⌉. The transfer to depth is proved at `K/Towers/Secure.lean:17–21`.
3. With that derived premise, `K/Chains/Parameters.lean:19–25,44–68` gives a nonconstant chain fitting 2^m inputs. It needs log size ≥ 2m − 16u and the composition costs depth ≤ 2m + C(log m)u. For u = ⌈m^(3/4)⌉ the difference is o(m). The same bounds work for either measure by `K/Formulas/Functions.lean:69–72`. The gain and upper bound contradict one another at `K/Tight.lean:48–52`.

The explicit-chain result at `K/Tight.lean:55` uses **WeakConjecture** to reach that premise directly. It holds eventually and asserts arity **at most** 2^m before padding. The unconditional proof does not identify which g works.

### Further results in the Lean README and paper

- **Weaker conjectures.** `tex/partial.tex:9–46`, `K/Definitions.lean:99–124` and `K/Logarithmic.lean:30–51` cover self-composition, a multiple of the minimum, gain over every short inner, nonnegative fractions summing to more than one, and random outer functions. Each has the same partial refutation and total collapse implication. The “some deep outer” version is handled at `K/Logarithmic/Implications.lean:45–65`. Minimum gives total self-composition (lines 37–43). The proof of partial Minimum separately uses a total extension of the merged function at `K/Logarithmic/SelfComposition.lean:106–132`. This avoids conflating a partial outer with a total one.
- **Larger losses and size.** `tex/size.tex:5–22`, `K/Statements.lean:55–62` and `K/Logarithmic.lean:53–62` cover real 1 ≤ a < 2. For partial inners, c logᵃ(mn) fails. For total inners it implies eventual nondeterministic binary circuits for each coNP language of size 2^O(logᵃ N). This conclusion alone does not state PH collapse for a > 1. Both measures are covered, including for this extension.
- **Certificates.** `K/Certificates/GrothSahai.lean:24–34,44–58,64–80` proves completeness for a solution, extraction given θA = 0 and θ·v = 1, and equality of real and simulated laws when v = At. The last two conditions describe different modes. `K/Certificates/TwoProofs.lean:38–43,76–85,115–126` constructs the extractor for one of the two proofs and derives computational witness indistinguishability from the exact indistinguishability premise. The proof uses its own matrix as disclosed at lines 11–12 and `lean/README.md:52`.
- **Classes.** The conditional certificate argument at `K/Certificates/Attacker.lean:69–84` requires certifiable validity, a Δ margin, average hardness, and cheap checked functions. The conjecture branches supply these conditions in `K/Logarithmic/EveryInner.lean:119–137` and `K/Logarithmic/SelfComposition.lean:135–154`. `K/Certificates/Classes.lean:29–71` and `S/Complexity/Classes/Advice.lean:112` give the class-level consequences. The separation argument instead uses a language in P (`K/Inversion/Language.lean:16–37`) and the linear upper bound that P ⊆ NC¹ would entail.

## 2. Assumptions, model boundaries and disclosure

**Logical assumptions.** The stated trust claim is at `lean/README.md:5`. Every one of the 56 named results has dependencies confined to `propext`, `Classical.choice` and `Quot.sound`. A closed proof of an implication can still have a strong antecedent. Axiom output alone would miss this, so the expanded propositions and uses of their hypotheses are included below.

**Function model.** `K/Definitions.lean:20–80` uses log base 2 and the least depth or log of least literal count. Constants have size zero and `lg 0 = 0` (`K/Formulas/Logarithms.lean:14–16`). For finite index types, truth tables and attained minima rule out an empty-infimum artifact (`K/Formulas/Functions.lean:40–60,133–142`). A promise composition requires every row in the inner domain and the resulting vector in the outer domain. The cost is minimized over total extensions. Nonconstant partial functions must attain both outputs. The total version additionally requires full domain (`K/Definitions.lean:67–97`, `K/Logarithmic/Implications.lean:13–18`). Either nonconstancy condition excludes zero input bits (`K/Sanity.lean:87–95`). Unused input bits are allowed. The 2^m in Theorem 1.1 is arity, with no requirement of dependence on each bit.

**Probability and attacker model.** `K/Definitions.lean:56–57,120–124` specifies a failure fraction ≤ 2⁻ᵐ for conclusions and success on at least half the outer functions for the `RandomOuter` premise. These choices strengthen the respective result directions relative to an asymptotic random-function reading. `S/Probability/Definitions.lean:33,118–140` defines finite laws and conditioning. The event in `K/Steps.lean:84–88` has positive mass by the enumeration in `K/Encryption/Opening.lean:19–36`, including the nonempty filtered set at lines 32–34. Thus the zero-probability fallback is unused.

“Any attack” in `README.md:29` has a precise scope. It concerns a deterministic Boolean predictor given a **uniform valid puzzle**, t ≥ 1, integer s ≥ 2 and success ≥ 1/2 + 1/s. Its measure is at least Δ − C log₂(s·2ᵘ·t). For s = 2 a correct extension achieves the threshold (`K/Encryption/Opening.lean:65–72`). The inequality may give no positive lower bound when the overhead is large. This proves a formula-cost comparison. It does not specify a uniform algorithm outputting the entire inverse, security for arbitrary auxiliary inputs, or practical encryption security. There is no random oracle, signature idealization or assumed computational primitive. The ciphertext-only bound has its own parameters at `K/Encryption/Security.lean:128–131`. The intermediate distinguisher cost and advantage are defined at `K/Formulas/Indistinguishable.lean:14–19`. The worst-to-average and amplification steps are at `K/Inversion/AverageCase.lean:76` and `K/Formulas/Amplification.lean:76`.

**Chain lower bound.** `K/Steps.lean:124–126` requires 2·2ᵘ ≤ t, N ≥ 1 and **K log₂(Nt) ≤ Δ(depth,u)**. Under these conditions the strict conclusion is N² < 4L. The proof removes one share while retaining distinguishing advantage (`K/Chains/Khrapchenko.lean:92–101`), balances a formula using Spira (`S/Complexity/Boolean/Spira.lean:90`), and uses the simulated-chain distributions (`K/Chains/LowerBound.lean:64–103`). There is no unconditional guarantee of infinitely many such parameters in this lemma. The main proof supplies them inside the contradiction. `README.md:29–33,39`, `lean/README.md:11`, `K/Steps.lean:9–11` and `tex/chain.tex:36–40` disclose the dependence.

**Circuits and explicitness.** `S/Complexity/Definitions/Classes.lean:44,54–81` defines witnesses, advice and PH. Advice depends only on input length. `S/Complexity/Definitions/CircuitClasses.lean:7–8,31–33` uses eventual polynomial size and logarithmic depth for NC¹. Binary gates have fan-in ≤ 2 and circuit size counts gates (`S/Complexity/Definitions/Circuit.lean:4–6,69–82,114–115`). The witness length w in `K/Statements.lean:60–62` has no independent bound in the exported proposition. The construction obtains a short witness before discarding that bound (`K/Certificates/Circuits.lean:58–85`, `K/Certificates/Classes.lean:65–68`). A binary circuit with s gates can reference at most 2s witness inputs through gate arguments plus a possible direct output. Free unused witnesses do not give arbitrary computation. For the explicit family, `S/Complexity/Definitions/PolyTime.lean:7–10,19–25` uses a single Turing machine on encoded inputs including the unary index.

**What the paper-to-Lean mapping leaves out.** `lean/README.md:38–53` explicitly records the size and randomness conventions, the restricted oblivious-program lemma, the puzzle-only version of Lemma 9.9, the certificate variant of Lemma 13.3, and proof changes. Compare `tex/scheme.tex:117–123` with `K/Steps.lean:82–88`, and `K/Outer/Balanced.lean:21–36,107` for the certificate. The ⊕L-completeness remark, hazard-free remark and cited Pudlák example are excluded at `lean/README.md:45`. The README's “nothing assumed” is accurate for the closed statements in the stated logical sense, with these limitations on scope.

## 3. Gap and counterexample assessment

**No concrete undisclosed defect found.** In particular, the following checks distinguish edge cases from failures of the stated results.

- [Boundary.lean](Boundary.lean) lines 6–20 prove in the actual model that at t = 0 both bits satisfy `Hides`, and at t = 1 every input belongs to the recovery domain. For fixed U, B and Y at t ≥ 1, the equation in `K/Steps.lean:40–45` chooses exactly two distinct Z matrices out of 2^(t²). Thus the valid fraction is 2^(1−t²), which explains the README's “most strings” in the growing-width regime. Uniqueness needs t > 0 (`K/Encryption/Scheme.lean:37–40,76–77`). Invalid strings are asserted for t ≥ 2 (`K/Sanity.lean:214–221`). The tests would defeat overgeneralizations with those guards removed. They respect every exported guard.
- [Boundary.lean](Boundary.lean) lines 22–31 evaluate a two-input XOR tree and check its result by ordinary `decide`. This checks the cost convention on a concrete tree. The separate minimum-cost argument is `K/Sanity.lean:183–188`. The alternative XOR basis is tested at lines 196–205.
- The strong relation in `K/Definitions.lean:186–189` only constrains opposite outputs. The lower bound for g, together with existence of binary formulas for finite g (`K/Sanity.lean:190–194`), excludes constant g at large n. Nonconstant Boolean g takes both values, so rows can realize either value independently and g ⋄ g is nonconstant. The protocol does have required input pairs. See `K/Elementary/Strong.lean:13–29` and `K/Sanity.lean:223–229`.
- [Direct.lean](Direct.lean) lines 9–29 give an alternative derivation of the tight loss from Theorem 1.1 and the counting bound. Taking δ = (1 − max(c,0))/5 leaves enough slack for the outer cost, the composition overhead, c log₂ m and C. The argument bypasses the random-outer corollary and maximizer selection used at `K/Tight.lean:79–89`. [Instantiate.lean](Instantiate.lean) discharges the premise and checks the stronger conclusion that strict violations by **nonconstant pairs** occur infinitely often at n = 2^m. This simplifies the dependencies of one corollary. It leaves the main tower and chain argument intact.

## 4. Reproduction and command evidence

The bundled project delegates to a sibling Lake package (`lean/lakefile.toml:1–6`). In the isolated copy, the first `lake build KRW` from the common project failed during dependency fetching, before any note diagnostics. Here is [the original output](initial-build.log).

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
info: mathlib: cloning https://github.com/leanprover-community/mathlib4
info: stderr:
Cloning into '<audit_root>/megaswarm/000152-tight-krw-conjecture-false/results/build/000017-index-of-encryption-and-complexity-notes/.lake/packages/mathlib'...
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
exit=1
```

The fallback used the installed pinned Lean toolchain and read-only cached library artifacts. [compile.py](compile.py) checked all nine Git HEADs against the shared `lake-manifest.json`, then compiled the entire local import closure in dependency order with `lean --tstack=65536 -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false -j2 -o …`. These settings follow the common `lakefile.toml:3–17,708–711`. [lean-path.txt](lean-path.txt) records the object search path. The local source comparison covers all compiled KRW and Shared files. A final `git --no-optional-locks status --short -- .` within the note produced no output. A recursive `diff -qr` of its Lean directory against the isolated source copy returned exit 0. The external library binaries, toolchain and machine remain trusted. I did not rebuild Mathlib from source or run the publisher's separate `check.py` harness.

From the output root, the commands below use the retained isolated tree and cache. The compiler skips up-to-date objects on repeat runs. The audit's small Lake driver only sets up the environment for the checks.

```sh
python3 -u compile.py
python3 -B inventory.py
sh run-checks.sh
sh extra.sh
LEAN_PATH="$(cat lean-path.txt)" lake env lean --tstack=65536 --run Replay.lean KRW
```

**Build excerpt** from [build.log](build.log). The shared-library documentation warning has no proof obligation attached.

```text
mathlib d13f23b723b8a846827a245b89c10fc7d3f11612
plausible 118aa17ee84656b8bd727fef7c458ee8c833385c
LeanSearchClient ddf04cf3949fa556442341e87d47f9f6e6074707
importGraph e928b72544873815af278d38681b31c0293588e3
proofwidgets 106ff4fafc74ef4ac99d81dbf3ab399118f497a5
aesop 355695d523e41d0554926416cba2a2b3544fbbc9
Qq 6a489d9af5d0c47e5b259e2e8bcdfc1811b5a259
batteries f2effa3d803fda822b1f97b806c47cf2adfbcbc2
Cli e92c9f15fdfacc8536f31cfb3b7ad26c3c8cd204
closure 226 KRW 74
Shared.Complexity.PolyTime.Machine.Stacks Shared/Complexity/PolyTime/Machine/Stacks.lean:56:42: warning: Cmd.seq does not have a doc string
193/226 KRW.Tight 8.9s
204/226 KRW.Elementary.Explicit 8.8s
220/226 KRW.Separation 7.1s
225/226 KRW.Logarithmic 5.0s
226/226 KRW 4.0s
success 226
```

**Source scan** from [scan.log](scan.log) and [line-level hits](scan-hits.txt). In the note there are zero code hits for `sorry`, `sorryAx`, `admit`, `axiom`, `axioms`, `opaque`, `native_decide`, `partial`, `unsafe`, or embedded `#print axioms`. The 19 raw `partial` matches are in comments. The only local option change raises typeclass search size for one theorem (`K/Outer/Encrypted.lean:59–63`). The 31 shared `partial` definitions are tactic or metaprogram helpers under `S/Complexity/PolyTime/` and `S/LinearAlgebra/GrowthTactic.lean`. Ordinary `decide` and `noncomputable` are distinct from admitting proofs.

```text
SOUNDNESS.md False
Lean files 74 lines 7408 source theorem declarations 558
closure 226 shared 152 all copied sources byte-identical
Manifest 22 theorems + 34 steps
raw token hits {'noncomputable': 67, 'decide': 32, 'partial': 19, 'set_option': 1}
code token hits {'noncomputable': 67, 'decide': 31, 'set_option': 1}
shared code token hits {'noncomputable': 125, 'decide': 131, 'macro': 4, 'elab': 5, 'partial': 31, 'syntax': 3}
All unlisted scanner terms have count zero. See inventory.py for the token list.
main headers 22
```

**Type and axiom checks.** [Checks.lean](Checks.lean) issues `#check @…` and `#print axioms` for all 56 names. [Expanded.lean](Expanded.lean) assigns each main theorem to its source proposition body, checking the binders beyond the alias. Its [output](expanded.log) is empty on success. [AllAxioms.lean](AllAxioms.lean) queries Lean's `collectAxioms` for every declaration entry in the KRW and Shared modules. [validate.py](validate.py) verifies the manifest order, module coverage and axiom allowlist. The complete logs are [verification.log](verification.log), [checks.log](checks.log) and [all-axioms.log](all-axioms.log).

```text
lake env lean Checks.lean
Checks.lean exit=0
lake env lean Expanded.lean
Expanded.lean exit=0
lake env lean AllAxioms.lean
AllAxioms.lean exit=0
lake env lean Boundary.lean
Boundary.lean exit=0
lake env lean Direct.lean
Direct.lean exit=0
axiom lists for manifest Counter({'propext, Classical.choice, Quot.sound': 56})
main declarations 22 supporting declarations 34
KRW modules 74 declaration entries 1805
Shared modules 152 declaration entries 6482
Additional axioms outside allowlist: 0
Expanded proposition checks: 22
All checks passed.
KRW.every_outer_function_is_almost_free : KRW.EveryOuterFunctionIsAlmostFree
'KRW.every_outer_function_is_almost_free' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.random_function_is_deep : KRW.RandomFunctionIsDeep
'KRW.random_function_is_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.random_outer_function_falls_short : KRW.RandomOuterFunctionFallsShort
'KRW.random_outer_function_falls_short' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.tight_forms_are_false : KRW.TightFormsAreFalse
'KRW.tight_forms_are_false' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.any_logarithmic_loss : KRW.AnyLogarithmicLoss
'KRW.any_logarithmic_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.composed_with_itself : KRW.ComposedWithItself
'KRW.composed_with_itself' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.weaker_hypotheses : KRW.WeakerHypotheses
'KRW.weaker_hypotheses' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.larger_losses : KRW.LargerLosses
'KRW.larger_losses' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.explicit_under_weak_conjecture : KRW.ExplicitUnderWeakConjecture
'KRW.explicit_under_weak_conjecture' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.open_forms_separate : KRW.OpenFormsSeparate
'KRW.open_forms_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.weaker_hypotheses_separate : KRW.WeakerHypothesesSeparate
'KRW.weaker_hypotheses_separate' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.elementary_example : KRW.ElementaryExample
'KRW.elementary_example' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.explicit_example : KRW.ExplicitExample
'KRW.explicit_example' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.maximum_instead_of_sum : KRW.MaximumInsteadOfSum
'KRW.maximum_instead_of_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.inversion_is_at_most_quadratic : KRW.InversionIsAtMostQuadratic
'KRW.inversion_is_at_most_quadratic' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.opening_is_one_inversion : KRW.OpeningIsOneInversion
'KRW.opening_is_one_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.every_attack_inverts : KRW.EveryAttackInverts
'KRW.every_attack_inverts' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.tower_is_one_inversion : KRW.TowerIsOneInversion
'KRW.tower_is_one_inversion' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.conjecture_makes_inversion_deep : KRW.ConjectureMakesInversionDeep
'KRW.conjecture_makes_inversion_deep' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.chain_is_quick_to_check : KRW.ChainIsQuickToCheck
'KRW.chain_is_quick_to_check' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.chain_is_slow_to_open : KRW.ChainIsSlowToOpen
'KRW.chain_is_slow_to_open' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.maximum_on_chains : KRW.MaximumOnChains
'KRW.maximum_on_chains' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Additional tests and kernel replay** from [boundary.log](boundary.log), [extra.log](extra.log) and [replay.log](replay.log). [Replay.lean](Replay.lean) uses Lean's own kernel to replay local declarations over a separate Mathlib and Lean environment. Lean's replay API skips unsafe and partial entries. The driver rejects any skipped theorem. This provides a second check using the same kernel.

```text
(2, 4, [false, true, true, false])
'KRW.Audit.zero_width' depends on axioms: [propext, Classical.choice, Quot.sound]
'KRW.Audit.width_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'KRW.Audit.xor_check' depends on axioms: [propext]
+ lake env lean build/000152-tight-krw-conjecture-false/lean/KRW.lean
+ lake env lean -o objects/Direct.olean Direct.lean
'KRW.Audit.violations' depends on axioms: [propext, Classical.choice, Quot.sound]
'KRW.Audit.tight_direct' depends on axioms: [propext, Classical.choice, Quot.sound]
+ lake env lean Instantiate.lean
'KRW.Audit.direct_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'KRW.Audit.frequent_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
+ echo 'extra checks passed'
extra checks passed
root=KRW modules=226 unique=8243 theorem_entries=5582 unsafe_or_partial_entries=71
Kernel replay completed.
replay exit=0
```

## Appendix A. Exact signatures of all 22 main exports

Each heading is fully qualified. The first line of each block preserves the source spelling, including root qualification where present, up to the proof assignment. The following definition is the exact proposition body. The blocks are excerpts in their original namespace and open-declaration context. In particular, `∃ᶠ` means frequently, hence arbitrarily large natural numbers here, and `∀ᶠ` means eventually. The collapse wrapper used by several signatures is defined at `K/Statements.lean:41–42`.

```lean
def FalseUnlessCollapse (H : Version → Prop) : Prop :=
  ¬ H .mayBePartial ∧ (H .total → coNP ⊆ withAdvice NP ∧ PH = SigmaP 3)
```

### `KRW.every_outer_function_is_almost_free`

`lean/KRW/Tight.lean:31` and `lean/KRW/Statements.lean:20–22`

```lean
theorem every_outer_function_is_almost_free : EveryOuterFunctionIsAlmostFree
def EveryOuterFunctionIsAlmostFree : Prop :=
  ∀ (M : Measure), ∀ ε > (0 : ℝ), ∃ᶠ m : ℕ in atTop, ∃ g : BoolFn (Fin (2 ^ m)), g.NonConstant ∧
    ∀ f : BoolFn (Fin m), M.of (f ⋄ g) ≤ M.of g + ε * m
```

### `KRW.random_function_is_deep`

`lean/KRW/Tight.lean:60` and `lean/KRW/Statements.lean:25–26`

```lean
theorem random_function_is_deep : RandomFunctionIsDeep
def RandomFunctionIsDeep : Prop :=
  ∀ (M : Measure), ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ForRandom m fun f => |M.of f - m| ≤ ε * m
```

### `KRW.random_outer_function_falls_short`

`lean/KRW/Tight.lean:65` and `lean/KRW/Statements.lean:29–32`

```lean
theorem random_outer_function_falls_short : RandomOuterFunctionFallsShort
def RandomOuterFunctionFallsShort : Prop :=
  ∀ (M : Measure) (α c c' : ℝ), 0 ≤ c → c < α → ∃ᶠ m : ℕ in atTop, ∃ g : BoolFn (Fin (2 ^ m)), g.NonConstant ∧
    let fallsShort (f : BoolFn (Fin m)) := M.of (f ⋄ g) < α * M.of f + M.of g - c * lg (2 ^ m) - c' * lg m
    ForRandom m fallsShort ∧ ∀ f, (∀ f' : BoolFn (Fin m), M.of f' ≤ M.of f) → fallsShort f
```

### `KRW.tight_forms_are_false`

`lean/KRW/Tight.lean:79` and `lean/KRW/Statements.lean:35–35`

```lean
theorem tight_forms_are_false : TightFormsAreFalse
def TightFormsAreFalse : Prop := ∀ (M : Measure) (c C : ℝ), c < 1 → ¬ Conjecture M (fun mn => c * lg mn + C) .total
```

### `KRW.any_logarithmic_loss`

`lean/KRW/Logarithmic.lean:50` and `lean/KRW/Statements.lean:45–45`

```lean
theorem any_logarithmic_loss : AnyLogarithmicLoss
def AnyLogarithmicLoss : Prop := ∀ (M : Measure) (c : ℝ), FalseUnlessCollapse (Conjecture M fun mn => c * lg mn)
```

### `KRW.composed_with_itself`

`lean/KRW/Logarithmic.lean:31` and `lean/KRW/Statements.lean:48–48`

```lean
theorem composed_with_itself : ComposedWithItself
def ComposedWithItself : Prop := ∀ M : Measure, FalseUnlessCollapse (SelfComposition M)
```

### `KRW.weaker_hypotheses`

`lean/KRW/Logarithmic.lean:45` and `lean/KRW/Statements.lean:51–53`

```lean
theorem weaker_hypotheses : WeakerHypotheses
def WeakerHypotheses : Prop :=
  ∀ M : Measure, FalseUnlessCollapse (Minimum M) ∧ FalseUnlessCollapse (EveryInner M) ∧
    FalseUnlessCollapse (Fractions M) ∧ FalseUnlessCollapse (RandomOuter M)
```

### `KRW.larger_losses`

`lean/KRW/Logarithmic.lean:54` and `lean/KRW/Statements.lean:57–62`

```lean
theorem larger_losses : LargerLosses
def LargerLosses : Prop :=
  ∀ (M : Measure) (a c : ℝ), 1 ≤ a → a < 2 →
    ¬ Conjecture M (fun mn => c * lg mn ^ a) .mayBePartial ∧
    (Conjecture M (fun mn => c * lg mn ^ a) .total → ∀ A ∈ coNP, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∃ (w s : ℕ) (V : BoolFn (Fin N ⊕ Fin w)), InSize .binary V s ∧ lg s ≤ C * lg N ^ a ∧
        ∀ x, List.ofFn x ∈ A ↔ ∃ y, V (Sum.elim x y))
```

### `KRW.explicit_under_weak_conjecture`

`lean/KRW/Tight.lean:55` and `lean/KRW/Statements.lean:67–73`

```lean
theorem explicit_under_weak_conjecture : ExplicitUnderWeakConjecture
def ExplicitUnderWeakConjecture : Prop :=
  WeakConjecture → ∀ (M : Measure), ∀ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop,
    let l := 2 ^ ⌈(m : ℝ) ^ (3 / 4 : ℝ)⌉₊
    let t := m * l
    let N := 2 ^ m / (3 * t ^ 2)
    Fintype.card (ChainBit N l t) ≤ 2 ^ m ∧ (chain N l t).NonConstant ∧
      ∀ f : BoolFn (Fin m), M.of (f ⋄ chain N l t) ≤ M.of (chain N l t) + ε * m
```

### `KRW.open_forms_separate`

`lean/KRW/Separation.lean:45` and `lean/KRW/Statements.lean:76–78`

```lean
theorem open_forms_separate : OpenFormsSeparate
def OpenFormsSeparate : Prop :=
  (WeakConjecture → ¬ P ⊆ NC 1) ∧
    ∀ (M : Measure) (a : ℕ) (c : ℝ), Conjecture M (fun mn => c * lg mn ^ a) .total → ¬ P ⊆ NC 1
```

### `KRW.weaker_hypotheses_separate`

`lean/KRW/Separation.lean:57` and `lean/KRW/Statements.lean:81–82`

```lean
theorem weaker_hypotheses_separate : WeakerHypothesesSeparate
def WeakerHypothesesSeparate : Prop :=
  ∀ (M : Measure), ∀ H ∈ [SelfComposition, Minimum, EveryInner, Fractions, RandomOuter], H M .total → ¬ P ⊆ NC 1
```

### `KRW.elementary_example`

`lean/KRW/Elementary/Monotone.lean:81` and `lean/KRW/Statements.lean:89–93`

```lean
theorem elementary_example : ElementaryExample
def ElementaryExample : Prop :=
  ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ n : ℕ in atTop, ∃ g : BoolFn (Fin n), Monotone g ∧
    (∀ F : BinaryFormula (Fin n), F.eval = g → c * n ^ 2 / lg n ≤ F.size) ∧
    (∃ F : DeMorganFormula (Fin n × Fin n), F.IsMonotone ∧ F.eval = g ⋄ g ∧ F.depth ≤ 3 * lg n + C) ∧
    ∃ π : Protocol _ _ _, π.Solves (StrongComposition g g) ∧ π.cost ≤ 3 * lg n + C
```

### `KRW.explicit_example`

`lean/KRW/Elementary/Explicit.lean:191` and `lean/KRW/Statements.lean:97–99`

```lean
theorem explicit_example : ExplicitExample
def ExplicitExample : Prop :=
  ∃ G : ∀ k, BoolFn (Fin (3 * k ^ 2)), (PolyTime fun x : Σ k, Fin (3 * k ^ 2) → Bool => G x.1 x.2) ∧
    ∃ c > (0 : ℝ), ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, c * k ^ 3 / lg k ≤ L (G k) ∧ D (G k ⋄ G k) ≤ 5 * lg k + C
```

### `KRW.maximum_instead_of_sum`

`lean/KRW/Encryption/Evaluation.lean:137` and `lean/KRW/Steps.lean:53–55`

```lean
theorem maximum_instead_of_sum : MaximumInsteadOfSum
def MaximumInsteadOfSum : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (m u t : ℕ) (f : BoolFn (Fin m)), 2 ≤ m → m * 2 ^ u ≤ t →
    M.ofPartial (f.toPartial ⋄ₚ recover (2 ^ u) t) ≤ max (M.ofPartial (recover (2 ^ u) t)) (2 * m) + C * (lg m * lg t)
```

### `KRW.inversion_is_at_most_quadratic`

`lean/KRW/Inversion/Step.lean:85` and `lean/KRW/Steps.lean:74–74`

```lean
theorem inversion_is_at_most_quadratic : InversionIsAtMostQuadratic
def InversionIsAtMostQuadratic : Prop := ∀ (M : Measure) (u : ℕ), Δ M u ≤ 2 * u ^ 2 + 4 * u + 1
```

### `KRW.opening_is_one_inversion`

`lean/KRW/Encryption/Opening.lean:65` and `lean/KRW/Steps.lean:78–80`

```lean
theorem opening_is_one_inversion : OpeningIsOneInversion
def OpeningIsOneInversion : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (u t : ℕ), 1 ≤ t →
    Δ M u - C * lg (2 * 2 ^ u * t) ≤ M.ofPartial (recover (2 ^ u) t) ∧ M.ofPartial (recover (2 ^ u) t) ≤ Δ M u + 2
```

### `KRW.every_attack_inverts`

`lean/KRW/Encryption/Opening.lean:38` and `lean/KRW/Steps.lean:84–88`

```lean
theorem every_attack_inverts : EveryAttackInverts
def EveryAttackInverts : Prop :=
  ∃ C : ℕ, ∀ (M : Measure) (u t s : ℕ) (attack : BoolFn (PuzzleBit (2 ^ u) t)), 1 ≤ t → 2 ≤ s →
    let g := recover (2 ^ u) t
    1 / 2 + 1 / (s : ℝ) ≤ ((unif _).cond (· ∈ g.Dom)).pr (fun x => attack x ∈ g x) →
      Δ M u - C * lg (s * 2 ^ u * t) ≤ M.of attack
```

### `KRW.tower_is_one_inversion`

`lean/KRW/Towers/OneInversion.lean:23` and `lean/KRW/Steps.lean:105–106`

```lean
theorem tower_is_one_inversion : TowerIsOneInversion
def TowerIsOneInversion : Prop :=
  ∀ (M : Measure) (k h n u : ℕ) (f : BoolFn (Fin n)), IsTower k h f → 2 ≤ k → h ≤ k → 10 * k * lg k ≤ u → M.of f ≤ Δ M u
```

### `KRW.conjecture_makes_inversion_deep`

`lean/KRW/Towers/Deep.lean:52` and `lean/KRW/Steps.lean:113–115`

```lean
theorem conjecture_makes_inversion_deep : ConjectureMakesInversionDeep
def ConjectureMakesInversionDeep : Prop :=
  (∀ M : Measure, Minimum M .total ∨ EveryInner M .total ∨ SelfComposition M .total → InversionIsDeep M) ∧
    (WeakConjecture → InversionIsDeep .depth)
```

### `KRW.chain_is_quick_to_check`

`lean/KRW/Chains/Basic.lean:128` and `lean/KRW/Steps.lean:121–122`

```lean
theorem _root_.KRW.chain_is_quick_to_check : ChainIsQuickToCheck
def ChainIsQuickToCheck : Prop :=
  ∃ C : ℕ, ∀ N l t : ℕ, 2 ≤ t → l ≤ t → D (fun x : ChainBit N l t → Bool => Chain.Consistent x) ≤ lg N + C * lg t
```

### `KRW.chain_is_slow_to_open`

`lean/KRW/Chains/LowerBound.lean:79` and `lean/KRW/Steps.lean:125–126`

```lean
theorem _root_.KRW.chain_is_slow_to_open : ChainIsSlowToOpen
def ChainIsSlowToOpen : Prop :=
  ∃ K : ℕ, ∀ u t N : ℕ, 2 * 2 ^ u ≤ t → 1 ≤ N → K * lg (N * t) ≤ Δ .depth u → N ^ 2 < 4 * L (chain N (2 ^ u) t)
```

### `KRW.maximum_on_chains`

`lean/KRW/Chains/UpperBound.lean:60` and `lean/KRW/Steps.lean:130–132`

```lean
theorem _root_.KRW.maximum_on_chains : MaximumOnChains
def MaximumOnChains : Prop :=
  ∃ C : ℕ, ∀ (m N l : ℕ) (f : BoolFn (Fin m)), 2 ≤ m → 1 ≤ l →
    D (f ⋄ chain N l (m * l)) ≤ 2 * max (m : ℝ) (lg N) + C * (lg m * lg (m * l))
```

## Appendix B. Additional checked signatures and axiom lists

| Supporting result | Declaration |
|---|---|
| `KRW.conjecture_total_iff` | `lean/KRW/Sanity.lean:23` |
| `KRW.between_max_and_sum` | `lean/KRW/Sanity.lean:53` |
| `KRW.between_outer_and_sum` | `lean/KRW/Sanity.lean:74` |
| `KRW.conjecture_with_linear_loss` | `lean/KRW/Sanity.lean:98` |
| `KRW.Measure.exists_cost_eq` | `lean/KRW/Formulas/Functions.lean:53` |
| `KRW.Measure.exists_extension` | `lean/KRW/Formulas/Functions.lean:138` |
| `KRW.Puzzle.mem_recover` | `lean/KRW/Encryption/Scheme.lean:76` |
| `KRW.khrapchenko` | `lean/KRW/Chains/Khrapchenko.lean:107` |
| `KRW.nest` | `lean/KRW/Encryption/Nesting.lean:33` |
| `KRW.loss_le_min` | `lean/KRW/Sanity.lean:108` |
| `KRW.conjecture_of_large` | `lean/KRW/Sanity.lean:119` |
| `KRW.weak_conjecture_for_shallow_outer` | `lean/KRW/Sanity.lean:160` |
| `KRW.weaker_hypotheses_follow` | `lean/KRW/Sanity.lean:171` |
| `KRW.of_parity` | `lean/KRW/Sanity.lean:184` |
| `KRW.exists_binaryFormula` | `lean/KRW/Sanity.lean:191` |
| `KRW.binaryFormula_parity` | `lean/KRW/Sanity.lean:197` |
| `KRW.two_mul_le_Δ` | `lean/KRW/Sanity.lean:208` |
| `KRW.recover_is_partial` | `lean/KRW/Sanity.lean:215` |
| `KRW.D_le_of_solves_strong` | `lean/KRW/Sanity.lean:224` |
| `KRW.elementary_example_refutes` | `lean/KRW/Elementary/Monotone.lean:109` |
| `KRW.Fractions.minimum` | `lean/KRW/Logarithmic/Implications.lean:30` |
| `KRW.everyInner_of_deep_outer` | `lean/KRW/Logarithmic/Implications.lean:46` |
| `KRW.of_program_le_Δ` | `lean/KRW/Inversion/Paths.lean:28` |
| `KRW.of_stack` | `lean/KRW/Towers/Basic.lean:12` |
| `KRW.IsTower.arity` | `lean/KRW/Towers/Basic.lean:15` |
| `KRW.IsTower.exists_program` | `lean/KRW/Towers/CookMertz.lean:122` |
| `KRW.nonempty_nesting` | `lean/KRW/Encryption/Nesting.lean:111` |
| `KRW.exists_remove_block` | `lean/KRW/Chains/Khrapchenko.lean:94` |
| `KRW.Chain.bounds_meet` | `lean/KRW/Chains/Parameters.lean:19` |
| `KRW.GrothSahai.complete` | `lean/KRW/Certificates/GrothSahai.lean:44` |
| `KRW.GrothSahai.sound` | `lean/KRW/Certificates/GrothSahai.lean:52` |
| `KRW.GrothSahai.law_prove` | `lean/KRW/Certificates/GrothSahai.lean:66` |
| `KRW.complementable_of_shallow` | `lean/KRW/Certificates/Attacker.lean:72` |
| `KRW.SelfComposition.balanced` | `lean/KRW/Outer/Balanced.lean:107` |

The following is the supporting-results portion of `lake env lean Checks.lean`. Explicit binders are displayed by `#check @…`. The associated source declarations are indexed in [inventory.tsv](inventory.tsv).

```text
@KRW.conjecture_total_iff : ∀ {M : KRW.Measure} {loss : ℕ → ℝ},
  KRW.Conjecture M loss KRW.Version.total ↔
    ∀ (m n : ℕ) (f : KRW.BoolFn (Fin m)) (g : KRW.BoolFn (Fin n)),
      f.NonConstant → g.NonConstant → M.of f + M.of g - loss (m * n) ≤ M.of (f.comp g)
'KRW.conjecture_total_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.between_max_and_sum : ∀ {ι κ : Type} [Finite ι] [Finite κ] {M : KRW.Measure} {f : KRW.BoolFn ι}
  {g : KRW.PartialFn κ},
  f.NonConstant →
    g.NonConstant →
      max (M.of f) (M.ofPartial g) ≤ M.ofPartial (f.toPartial.comp g) ∧
        M.ofPartial (f.toPartial.comp g) ≤ M.of f + M.ofPartial g
'KRW.between_max_and_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.between_outer_and_sum : ∀ {ι κ : Type} [Finite ι] [Finite κ] {M : KRW.Measure} {f : KRW.PartialFn ι}
  {g : KRW.PartialFn κ},
  g.NonConstant → M.ofPartial f ≤ M.ofPartial (f.comp g) ∧ M.ofPartial (f.comp g) ≤ M.ofPartial f + M.ofPartial g
'KRW.between_outer_and_sum' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.conjecture_with_linear_loss : ∀ (M : KRW.Measure) (V : KRW.Version),
  KRW.Conjecture M (fun mn => ↑mn + KRW.lg mn + 2) V
'KRW.conjecture_with_linear_loss' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.Measure.exists_cost_eq : ∀ {ι : Type} [Finite ι] (M : KRW.Measure) (f : KRW.BoolFn ι),
  ∃ F, F.eval = f ∧ M.cost F = M.of f
'KRW.Measure.exists_cost_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.Measure.exists_extension : ∀ {κ : Type} [Finite κ] (M : KRW.Measure) (g : KRW.PartialFn κ),
  ∃ G, G.Extends g ∧ M.of G = M.ofPartial g
'KRW.Measure.exists_extension' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.Puzzle.mem_recover : ∀ {l t : ℕ},
  0 < t → ∀ {x : KRW.PuzzleBit l t → Bool} {b : Bool}, b ∈ KRW.recover l t x ↔ (KRW.Puzzle.ofBits x).Holds b
'KRW.Puzzle.mem_recover' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.khrapchenko : ∀ (N : ℕ), N ^ 2 ≤ KRW.L fun x => decide (∑ i, KRW.toF2 (x i) = 1)
'KRW.khrapchenko' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.nest : ∀ {m : ℕ} {C : Type} [inst : Fintype C] [inst_1 : DecidableEq C] (S E : Fin m → Matrix C C Complexity.F2)
  (μ : Fin m → Complexity.F2) (P : ℕ → Matrix C C Complexity.F2),
  (∀ (i : Fin m), S i * P (↑i + 1) * (E i).transpose = μ i • P ↑i) →
    (List.ofFn S).prod * P m * (List.ofFn E).prod.transpose = (∏ i, μ i) • P 0
'KRW.nest' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.loss_le_min : ∀ {ι κ : Type} [Finite ι] [Finite κ] {M : KRW.Measure} {f : KRW.BoolFn ι} {g : KRW.PartialFn κ},
  f.NonConstant →
    g.NonConstant → M.of f + M.ofPartial g - min (M.of f) (M.ofPartial g) ≤ M.ofPartial (f.toPartial.comp g)
'KRW.loss_le_min' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.conjecture_of_large : ∀ {M : KRW.Measure} {V : KRW.Version} {c C : ℝ} {k : ℕ},
  0 ≤ c →
    (∀ m ≥ k,
        ∀ n ≥ k,
          ∀ (f : KRW.BoolFn (Fin m)) (g : KRW.PartialFn (Fin n)),
            f.NonConstant →
              V.Allows g → M.of f + M.ofPartial g - (c * KRW.lg (m * n) + C) ≤ M.ofPartial (f.toPartial.comp g)) →
      ∃ C', KRW.Conjecture M (fun mn => c * KRW.lg mn + C') V ∧ KRW.Conjecture M (fun mn => (c + C') * KRW.lg mn) V
'KRW.conjecture_of_large' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.weak_conjecture_for_shallow_outer : ∀ {K : ℝ} {m n : ℕ} {f : KRW.BoolFn (Fin m)},
  f.NonConstant →
    2 ≤ n → ↑(KRW.D f) ≤ K * KRW.lg (m * n) → ∃ g, ↑(KRW.D f) + ↑n - (K + 7) * KRW.lg (m * n) ≤ ↑(KRW.D (f.comp g))
'KRW.weak_conjecture_for_shallow_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.weaker_hypotheses_follow : ∀ {M : KRW.Measure} {V : KRW.Version} {c : ℝ},
  KRW.Conjecture M (fun mn => c * KRW.lg mn) V →
    KRW.Fractions M V ∧
      KRW.Minimum M V ∧ KRW.RandomOuter M V ∧ KRW.EveryInner M V ∧ KRW.SelfComposition M KRW.Version.total
'KRW.weaker_hypotheses_follow' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.of_parity : ∀ (M : KRW.Measure) (k : ℕ), (M.of fun x => decide (∑ i, KRW.toF2 (x i) = 1)) = 2 * ↑k
'KRW.of_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.exists_binaryFormula : ∀ {ι : Type} [Finite ι] (M : KRW.Measure) (g : KRW.BoolFn ι),
  ∃ B, B.eval = g ∧ KRW.lg B.size ≤ M.of g
'KRW.exists_binaryFormula' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.binaryFormula_parity : ∀ {ι : Type} (s : Finset ι),
  ∃ B, B.size = s.card ∧ ∀ (x : ι → Bool), KRW.toF2 (B.eval x) = ∑ i ∈ s, KRW.toF2 (x i)
'KRW.binaryFormula_parity' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.two_mul_le_Δ : ∀ (M : KRW.Measure) (u : ℕ), 2 * ↑u ≤ KRW.Δ M u
'KRW.two_mul_le_Δ' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.recover_is_partial : ∀ {l t : ℕ}, 2 ≤ t → (KRW.recover l t).NonConstant ∧ PFun.Dom (KRW.recover l t) ≠ Set.univ
'KRW.recover_is_partial' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.D_le_of_solves_strong : ∀ {ι κ : Type} {f : KRW.BoolFn ι} {g : KRW.BoolFn κ}
  {π : Communication.Protocol (ι × κ → Bool) (ι × κ → Bool) (ι × κ)},
  π.Solves (KRW.StrongComposition f g) → KRW.D (f.comp g) ≤ π.cost
'KRW.D_le_of_solves_strong' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.elementary_example_refutes : ∀ {c : ℝ},
  c < 1 / 2 →
    ∀ (C : ℝ),
      ∀ᶠ (n : ℕ) in Filter.atTop,
        ∃ g,
          Monotone g ∧
            ∃ F π,
              F.IsMonotone ∧
                F.eval = g.comp g ∧
                  π.Solves (KRW.StrongComposition g g) ∧
                    ∀ (B : KRW.BinaryFormula (Fin n)),
                      B.eval = g → ↑(max F.depth π.cost) < KRW.lg B.size + KRW.lg B.size - (c * KRW.lg (n * n) + C)
'KRW.elementary_example_refutes' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.Fractions.minimum : ∀ {M : KRW.Measure} {V : KRW.Version}, KRW.Fractions M V → KRW.Minimum M V
'KRW.Fractions.minimum' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.everyInner_of_deep_outer : ∀ {M : KRW.Measure} {V : KRW.Version} {c ε : ℝ},
  0 < ε →
    (∀ᶠ (m : ℕ) in Filter.atTop,
        ∀ (n : ℕ) (g : KRW.PartialFn (Fin n)),
          V.Allows g →
            ∃ f, ↑m / 2 ≤ M.of f ∧ ε * M.of f + M.ofPartial g - c * KRW.lg (m * n) ≤ M.ofPartial (f.toPartial.comp g)) →
      KRW.EveryInner M V
'KRW.everyInner_of_deep_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.of_program_le_Δ : ∀ {ι S : Type} [Finite ι] [inst : Fintype S] {u : ℕ} {M : KRW.Measure}
  (B : Complexity.ObliviousProgram ι S) (start : S) (accept : S → Bool),
  (List.length B + 1) * Fintype.card S ≤ 2 ^ u → (M.of fun x => accept (B.run x start)) ≤ KRW.Δ M u
'KRW.of_program_le_Δ' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.of_stack : ∀ {m n : ℕ} {M : KRW.Measure} (f : KRW.BoolFn (Fin m)) (g : KRW.BoolFn (Fin n)),
  M.of (KRW.stack f g) = M.of (f.comp g)
'KRW.of_stack' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.IsTower.arity : ∀ {k h n : ℕ} {f : KRW.BoolFn (Fin n)}, KRW.IsTower k h f → n = k ^ h
'KRW.IsTower.arity' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.IsTower.exists_program : ∀ {k h n : ℕ} {f : KRW.BoolFn (Fin n)},
  KRW.IsTower k h f →
    2 ≤ k →
      h ≤ k →
        ∃ S x B start accept,
          (List.length B + 1) * Fintype.card S ≤ k ^ (10 * k) ∧ ∀ (x : Fin n → Bool), accept (B.run x start) = f x
'KRW.IsTower.exists_program' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.nonempty_nesting : ∀ {m : ℕ} {Λ T : Type} [inst : Fintype Λ] [inst_1 : DecidableEq Λ] [inst_2 : Fintype T]
  [inst_3 : DecidableEq T] [Nonempty Λ], 0 < m → m * Fintype.card Λ ≤ Fintype.card T → Nonempty (KRW.Nesting m Λ T)
'KRW.nonempty_nesting' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.exists_remove_block : ∀ {ι κ : Type} [inst : Fintype κ] (P₁ P₀ : Law (ι → Bool)) [Nonempty κ]
  (block : ι → Option κ) (G : Complexity.DeMorganFormula ι),
  (∀ x ∈ P₁.support, G.eval x = true) →
    (∀ x ∈ P₀.support, G.eval x = false) →
      ∃ j G',
        G'.size ≤ G.size ∧
          DependsOn G'.eval {v | block v ≠ some j} ∧
            1 - √↑G.size / ↑(Fintype.card κ) ≤ (P₁.pr fun x => G'.eval x = true) - P₀.pr fun x => G'.eval x = true
'KRW.exists_remove_block' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.Chain.bounds_meet : ∃ K C,
  ∀ (m u : ℕ),
    2 ≤ m →
      KRW.lg m ≤ ↑u →
        6 * u ≤ m →
          ↑K * ↑m ≤ KRW.Δ KRW.Measure.depth u →
            have t := m * 2 ^ u;
            have N := 2 ^ m / (3 * t ^ 2);
            Fintype.card (KRW.ChainBit N (2 ^ u) t) ≤ 2 ^ m ∧
              (KRW.chain N (2 ^ u) t).NonConstant ∧
                2 * ↑m - 16 * ↑u ≤ KRW.lg (KRW.L (KRW.chain N (2 ^ u) t)) ∧
                  ∀ (f : KRW.BoolFn (Fin m)), ↑(KRW.D (f.comp (KRW.chain N (2 ^ u) t))) ≤ 2 * ↑m + ↑C * (KRW.lg m * ↑u)
'KRW.Chain.bounds_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.GrothSahai.complete : ∀ {C Λ V H : Type} [inst : Fintype Λ] [inst_1 : Fintype V] (A : Matrix C Λ Complexity.F2)
  (v : C → Complexity.F2) {e : V → Complexity.F2} {K : H → Matrix V V Complexity.F2} {z : V → Complexity.F2},
  KRW.Solves e K z →
    ∀ (r : KRW.GrothSahai.Coins Λ V H), KRW.GrothSahai.Accepts A v e K (KRW.GrothSahai.prove A v e K z r)
'KRW.GrothSahai.complete' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.GrothSahai.sound : ∀ {C Λ V H : Type} [inst : Fintype Λ] [inst_1 : Fintype V] {A : Matrix C Λ Complexity.F2}
  {v : C → Complexity.F2} {e : V → Complexity.F2} {K : H → Matrix V V Complexity.F2} [inst_2 : Fintype C]
  {θ : C → Complexity.F2},
  Matrix.vecMul θ A = 0 →
    θ ⬝ᵥ v = 1 →
      ∀ {π : KRW.GrothSahai.Proof C Λ V H}, KRW.GrothSahai.Accepts A v e K π → KRW.Solves e K (Matrix.vecMul θ π.1)
'KRW.GrothSahai.sound' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.GrothSahai.law_prove : ∀ {C Λ V H : Type} [inst : Fintype Λ] [inst_1 : Fintype V] (A : Matrix C Λ Complexity.F2)
  {e : V → Complexity.F2} {K : H → Matrix V V Complexity.F2} {z : V → Complexity.F2} [inst_2 : Finite H]
  (t : Λ → Complexity.F2),
  KRW.Solves e K z → law (KRW.GrothSahai.prove A (A.mulVec t) e K z) = law (KRW.GrothSahai.simulate A t e K)
'KRW.GrothSahai.law_prove' depends on axioms: [propext, Classical.choice, Quot.sound]
KRW.complementable_of_shallow : ∃ C,
  ∀ (M : KRW.Measure) (σ : Type) [inst : Complexity.Bits σ] [KRW.Readable σ] (valid value : σ → Prop) (u : ℕ) (ℓ d : ℝ),
    1 ≤ ℓ →
      ↑u ≤ ℓ →
        KRW.lg (Complexity.len σ) ≤ ℓ →
          KRW.Certifiable ℓ valid →
            d + ↑C * ℓ ≤ KRW.Δ M u →
              M.HardOnAverage (d + ↑C * ℓ) (1 / 2) valid value →
                (∀ (n : ℕ) (accepts : σ × (Fin n → Bool) → Prop),
                    KRW.lg (Complexity.len (σ × (Fin n → Bool))) ≤ ↑C * ℓ →
                      M.Decides (↑C * ℓ) accepts →
                        (∀ (x : σ × (Fin n → Bool)), accepts x → valid x.1) →
                          M.Decides d fun x => accepts x ∧ value x.1) →
                  KRW.Complementable ℓ (↑C * (d + ℓ))
'KRW.complementable_of_shallow' depends on axioms: [propext, Classical.choice, Quot.sound]
@KRW.SelfComposition.balanced : ∀ {M : KRW.Measure} {V : KRW.Version},
  KRW.SelfComposition M V →
    ∀ {K : ℝ}, 0 ≤ K → ∃ K', ∀ᶠ (k : ℕ) in Filter.atTop, ∃ d, K * ↑k ≤ d ∧ d ≤ K' * ↑k ∧ Nonempty (KRW.Balanced M k d)
'KRW.SelfComposition.balanced' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Appendix C. Hypotheses behind the named predicates

These additional source excerpts fix the nested quantifiers and the distinction between total and partial inputs. Each uses its original namespace. The local scope at `K/Steps.lean:119` supplies classical decidability for the Boolean consistency check in Appendix A.

`lean/KRW/Definitions.lean:28–37`

```lean
/-- A total Boolean function of variables indexed by `ι`. A function on `n` bits is a `BoolFn (Fin n)`. -/
abbrev BoolFn (ι : Type) : Type := (ι → Bool) → Bool

/-- The function takes both values. -/
def BoolFn.NonConstant (f : BoolFn ι) : Prop := ∃ x y, f x ≠ f y

/-- The composition `(f ⋄ g)(x₁, …, xₘ) = f(g(x₁), …, g(xₘ))`. Its variable `(i, j)` is bit `j` of `xᵢ`. -/
def BoolFn.comp (f : BoolFn ι) (g : BoolFn κ) : BoolFn (ι × κ) := fun x => f fun i => g fun j => x (i, j)

@[inherit_doc] scoped infixr:75 " ⋄ " => BoolFn.comp
```

`lean/KRW/Definitions.lean:39–57`

```lean
/-- The least depth of a De Morgan formula for `f`. -/
def D (f : BoolFn ι) : ℕ := sInf {d | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.depth = d}

/-- The least size of a De Morgan formula for `f`. Leaves that are constants are not counted, which matters only if `f` is
constant. -/
def L (f : BoolFn ι) : ℕ := sInf {s | ∃ F : DeMorganFormula ι, F.eval = f ∧ F.size = s}

/-- The two measures for which the conjecture is made. -/
inductive Measure
  | depth
  | logSize

/-- `D(f)` or `log L(f)`. -/
def Measure.of : Measure → BoolFn ι → ℝ
  | .depth, f => D f
  | .logSize, f => lg (L f)

/-- The property `P` holds for a random function on `m` bits: it fails for a fraction of at most `2⁻ᵐ`. -/
def ForRandom (m : ℕ) (P : BoolFn (Fin m) → Prop) : Prop := 1 - 1 / 2 ^ m ≤ (unif (BoolFn (Fin m))).pr P
```

`lean/KRW/Definitions.lean:61–80`

```lean
/-- A partial Boolean function. In Mathlib, `b ∈ g x` says that `g` is defined at `x` and has the value `b`. -/
abbrev PartialFn (ι : Type) : Type := (ι → Bool) →. Bool

/-- A total function is a partial function that is defined everywhere. -/
def BoolFn.toPartial (f : BoolFn ι) : PartialFn ι := PFun.lift f

/-- The partial function takes both values. -/
def PartialFn.NonConstant (g : PartialFn ι) : Prop := ∀ b, ∃ x, b ∈ g x

/-- The composition is defined when all the values of `g` are defined, and `f` is defined on them. -/
def PartialFn.comp (f : PartialFn ι) (g : PartialFn κ) : PartialFn (ι × κ) := fun x =>
  Part.assert (∀ i, (g fun j => x (i, j)).Dom) fun defined => f fun i => (g fun j => x (i, j)).get (defined i)

@[inherit_doc] scoped infixr:75 " ⋄ₚ " => PartialFn.comp

/-- The total function `G` agrees with `g` wherever `g` is defined. -/
def BoolFn.Extends (G : BoolFn ι) (g : PartialFn ι) : Prop := ∀ x, ∀ b ∈ g x, G x = b

/-- The measure of a partial function is the least measure of a total function that extends it. -/
def Measure.ofPartial (M : Measure) (g : PartialFn ι) : ℝ := sInf (M.of '' {G : BoolFn ι | G.Extends g})
```

`lean/KRW/Definitions.lean:86–129`

```lean
/-- Whether the inner function has to be total. -/
inductive Version
  | total
  | mayBePartial

/-- The inner functions that a version speaks of. -/
def Version.Allows (V : Version) (g : PartialFn ι) : Prop := g.NonConstant ∧ (V = .total → g.Dom = Set.univ)

/-- **The KRW conjecture** with a given loss: `M(f ⋄ g) ≥ M(f) + M(g) - loss(mn)` for all non-constant `f` and `g`. -/
def Conjecture (M : Measure) (loss : ℕ → ℝ) (V : Version) : Prop :=
  ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
    M.of f + M.ofPartial g - loss (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- (Self-composition): `M(g ⋄ g) ≥ (1 + ε) M(g) - O(log n)`. -/
def SelfComposition (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ (n : ℕ) (g : PartialFn (Fin n)), V.Allows g →
    (1 + ε) * M.ofPartial g - c * lg n ≤ M.ofPartial (g ⋄ₚ g)

/-- (Minimum): `M(f ⋄ g) ≥ (1 + ε) min {M(f), M(g)} - O(log mn)`. -/
def Minimum (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
    (1 + ε) * min (M.of f) (M.ofPartial g) - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- (Every-inner): on top of every `g` with at most `2^(εm)` bits, some `f` adds `εm`. -/
def EveryInner (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), lg n ≤ ε * m → V.Allows g →
    ∃ f : BoolFn (Fin m), M.ofPartial g + ε * m ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- Each function adds a fraction of its measure: `M(f ⋄ g) ≥ α M(f) + β M(g) - O(log mn)` with `α + β > 1`. -/
def Fractions (M : Measure) (V : Version) : Prop :=
  ∃ α β c : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 1 < α + β ∧
    ∀ (m n : ℕ) (f : BoolFn (Fin m)) (g : PartialFn (Fin n)), f.NonConstant → V.Allows g →
      α * M.of f + β * M.ofPartial g - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- For every `g`, at least half of all `f` satisfy `M(f ⋄ g) ≥ ε M(f) + M(g) - O(log mn)`. -/
def RandomOuter (M : Measure) (V : Version) : Prop :=
  ∃ ε > (0 : ℝ), ∃ c : ℝ, ∀ᶠ m : ℕ in atTop, ∀ (n : ℕ) (g : PartialFn (Fin n)), V.Allows g →
    1 / 2 ≤ (unif (BoolFn (Fin m))).pr fun f =>
      ε * M.of f + M.ofPartial g - c * lg (m * n) ≤ M.ofPartial (f.toPartial ⋄ₚ g)

/-- **The weak KRW conjecture**: under every `f`, some `g` on `n` bits adds depth `n - O(log mn)`. -/
def WeakConjecture : Prop :=
  ∃ c : ℝ, ∀ (m n : ℕ) (f : BoolFn (Fin m)), f.NonConstant → 2 ≤ n →
    ∃ g : BoolFn (Fin n), (D f : ℝ) + n - c * lg (m * n) ≤ D (f ⋄ g)
```

`lean/KRW/Steps.lean:96–101`

```lean
/-- `IsTower k h f`: the function `f` is a composition of `h` functions on `k` bits. -/
inductive IsTower (k : ℕ) : ℕ → ∀ {n : ℕ}, BoolFn (Fin n) → Prop
  | id : IsTower k 0 fun x : Fin 1 → Bool => x 0
  | layer (f : BoolFn (Fin k)) : IsTower k 1 f
  | stack {h h' m n : ℕ} {f : BoolFn (Fin m)} {g : BoolFn (Fin n)} :
      IsTower k h f → IsTower k h' g → IsTower k (h + h') (stack f g)
```

`lean/KRW/Steps.lean:108–109`

```lean
/-- Inversion is deep enough for the scheme to be secure. -/
def InversionIsDeep (M : Measure) : Prop := ∃ γ > (0 : ℝ), ∀ᶠ u : ℕ in atTop, (u : ℝ) ^ (1 + γ) ≤ Δ M u
```

