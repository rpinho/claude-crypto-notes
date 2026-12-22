# Lean 4 claim-vs-proven audit · 000020-unconditional-pke

**Verdict — the headline theorem checks out in the stated circuit model.** All 78 note files and 378 repository dependencies compiled with Lean 4.34.1. The repository's kernel replay accepted all 14 named results across four groups, checked 36 additional proof steps and rejected all three negative controls. Direct axiom queries on 53 declarations, including the imported lower bound, found no axioms beyond `propext`, `Classical.choice` and `Quot.sound`.

**Scope matters.** This is a one-key, one-ciphertext guarantee against a specified gate budget for all sufficiently large lengths. It is compatible with the paper's reported RAM and key-reuse limitations. The statement gives no concrete deployment parameters or security against all polynomial-size circuits.

**One documentation correction.** At `Main.lean:30`, the least-length explanation needs a restriction such as n ≥ 2. Lean verifies the n = 1 exception. It affects neither the polynomial-time lemma nor the eventual security theorem. I found no concrete unsoundness or vacuity in the main result.

## Scope and source locations

The audited checkout is `a9d52cd52f439085d5bcb306a8c318cd258878e9`. All source references use one-based lines and these exact roots.

| References | Absolute root |
|---|---|
| `README.md`, `lean/…`, `tex/…` | `<repo>/notes/000020-unconditional-pke` |
| Unprefixed `.lean` files | `<repo>/notes/000020-unconditional-pke/lean/UnconditionalEncryption` |
| `S/` | `<repo>/notes/000017-index-of-encryption-and-complexity-notes/lean` |
| `C/` | `<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear` |
| Logs, scripts, build and excerpts | `<audit_root>/megaswarm/000020-unconditional-pke/results` |

No `SOUNDNESS.md` exists anywhere under this note. Disclosure assessments below use the two READMEs and the paper's TeX source. The note contains Lean, so the protocol's fallback for projects without Lean does not apply. [File inventory](files.md) covers every local Lean file. [Dependency ledger](closure.tsv) gives every original path, SHA-256, line count, internal import edge and source scan match for the 456 repository modules. Mathlib and the toolchain are outside that source scan.

## Claim ledger

The first two rows state the security result. The other rows distinguish supporting theorems, scope limits and motivating examples. The appendix gives the exact Lean propositions.

| Claim and source | What the formalization establishes |
|---|---|
| Unconditional public-key encryption with a growing gap, `README.md:5–11,65–66`, `tex/intro.tex:4–13` | `Main.lean:56–75` proves `MainTheorem` from `tradeoff`. A single polynomial-time generator produces a scheme for ⌈n/log₂ n⌉ message bits. Eventually its size is **at most** n, correctness holds for all coins, and the advantage at up to n(log₂ n)ᶜ gates is at most 2^(−n/log₂ n). The exponent is positive and existential. |
| Boolean and quantum circuits with unbounded depth and memory, `README.md:9`, `lean/README.md:14–15,45` | `Statements.lean:19–23` quantifies over fixed gate arity before the eventual length bound. `Wires.lean:99–111` gives the paper's model. Depth and finite memory have no independent cap. There is no uniform threshold over arities that grow with n in this statement. |
| Length tradeoff, `lean/README.md:12`, `tex/model.tex:29–33` | `Main.lean:18–26` proves `Tradeoff`. `Wires.lean:116–134` gives a single c > 0 for n/log₂ n ≤ ℓ ≤ cn, size ≤ n, advantage ≤ 2^(−ℓ) and gate budget (n/ℓ)ᶜ n. A sufficiently small fixed linear message fraction gives any prescribed constant gap. |
| A growing gap implies an NP circuit lower bound, `README.md:5,31`, `lean/README.md:13,24` | `Unavoidable.lean:70–77` proves the conditional transfer in `Statements.lean:49–51`. It requires a polynomial-time family, positive message length, size ≤ n, perfect correctness and Boolean security at T with advantage bound 1/4. `Sanity.lean:211–228` applies it to get one NP language with the superlinear bound at all large lengths. The statement about security against *all* efficient adversaries implying P ≠ NP is background. This note proves neither such security nor P ≠ NP. |
| Merkle's random table and query intuition, `README.md:13–19,37–45` | These motivate the construction. No random oracle appears in the game. The three-bit illustration checks out for independent fair bits, with six successes out of eight for each displayed comparison in [EdgeCases.lean](EdgeCases.lean). The Grover and historical claims are outside the formal coverage, as `lean/README.md:52` explains. |
| Cheap lookups, `README.md:23–29,33` | The one-word multiplexer and the cited M/log³ M result are context. The proved statement at `Statements/Construction.lean:28–30` has v ≥ 1, M = 2ᵛ, qv⁵ ≤ M and cost ≤ C·M·w. See `Lookups.lean:18–21,25–48`. The log⁵ distinction is **explicit** at `lean/README.md:52`. |
| Many lookups are expensive, including a random parity, `README.md:29–33` | `LowerBound.lean:1–13` imports the companion's theorem. For each fixed arity and every sufficiently large p it supplies some dyadic d,w with p^δ ≤ d ≤ w ≤ p. Its correlation bound is for a specified experiment with permuted labels, averaged over permutations with the absolute value **inside** that average. See `C/Definitions.lean:89–93`, `C/Statements.lean:44–58`, `tex/lookups.tex:15–23`. No claim of hardness at every word length follows. The repeated-word historical attribution is separate. |
| Public databases, nested puzzles, small honest circuits and perfect agreement, `README.md:33,47–53` | `Construction.lean:23–47,53–98` specifies the cells, public offsets, protocol and pad. `Puzzles.lean:107–154` handles identifier collisions. `Sanity.lean:236–253` tests the dependence on selected cells. `Size.lean:62–97` gives an actual family of size ≤ n and ≤ C times the public-key length. |
| Low-degree prediction and parity amplification, `README.md:37–41,51–53` | `Degree.lean:46–77` bounds **absolute correlation by 1/16** under uniform tables and coins for bounded transcript-dependent functions of degree d with 256d < N. It does not say every correlation is zero. `ToParity.lean:55–71` and `Security.lean:31–80` quantify the many-cell reduction. “Cannot guess” in the overview must be read with these thresholds and distributions. |
| Linear RAM cost, exponent ceiling and key reuse, `README.md:55–59`, `tex/limits.tex:2–10` | These are construction-specific limitations. `Statements/RandomAccess.lean:47–59` uses a word RAM, a specified input order, dimensions, puzzle systems and a correct small pad circuit as inputs. `Attack/RAM.lean:122–130` supplies the circuit existence and message encoding checks. `Statements/Attacks.lean:15–35` quantifies the circuit upper bound, failure for exponents **strictly greater** than 1/400 at advantage threshold 1/4, and an amortized comparison to any agreeing encryption circuit. No universal ceiling for other schemes is asserted. |
| Enormous sizes, no explicit usable parameters, `README.md:59–61`, `lean/README.md:22` | `Attack/StartingSize.lean:14–22` proves a **necessary** condition, log₂ n ≥ 2^5200, if an admissible word length exceeds one and n/ℓ ≤ log₂ n. It provides no sufficient cutoff. The practical target and the interactive result of another note are context. |
| Scope of the Lean proof, `README.md:63–66`, `lean/README.md:3,28–54` | The project explicitly names the external libraries, replacement sorting networks, fixed bit permutations, RAM convention and unformalized background. The paper's axiom claim appears at `tex/lean.tex:14–16`. Compiling imports together with this note is essential to checking it. |

## What the proof uses

### Correctness and existence

* At `Puzzles.lean:56–59,107–126,142–154`, a unique identifier decodes correctly. When a flag is set, both sides select zero. Thus `Protocol.keys_agree` needs no goodness or distribution hypothesis. `Design.decrypt_encrypt` cancels the same pad twice at `Construction.lean:100–103`. The five bijections and functional equations of `Implementation` at lines 110–127 transport this to every concrete coin string at lines 130–135. Agreement alone says nothing about secrecy.
* Goodness requires independence and the weight inequality at `Puzzles.lean:65–68`. `Protocol.IsStandard` fixes both systems at lines 156–169. `GoodSystems.lean:38–39,63–77` proves existence, including for every h. `Example.lean:43–47` is a worked execution. `Sanity.lean:265–267` explicitly proves the example system is **not good**. The example is no witness for the security premises.
* `Parameters.lean:16–51` fixes p, admissible word lengths, layout equations, sparsity, pad distance and circuit size. `Pad.lean:18–21` obtains the pad from the shared coding theorem. `Size/Search.lean:47–72` searches for good systems. `Size/StandardDesign.lean:104–130,145–157` bounds that search in the large-parameter regime and produces a computed design. `Size.lean:21–32,62–97` compiles it and discharges `IsTheConstruction`. The explicit empty fallback in `Size.lean:34–37,77` is outside the eventual guarantee.
* `ForLargeRatios` permits separate thresholds. `Estimates.lean:20–25` combines them by maximum. Lines 46–58 choose a threshold at least one and exclude zero lengths. `Main.lean:37–53` bounds the rounded ratio between √log₂ n and log₂ n. `Sanity.lean:203–208` puts this length in every eventual range. The counter-test `¬ ForLargeRatios (fun _ _ => False)` succeeds. A finite empty initial interval cannot discharge the asymptotic result.

### Security and the lower bound

1. `S/shared/Shared/Probability/Fourier/Definitions.lean:40` defines degree by vanishing Fourier coefficients above the cutoff. `Degree.lean:46–77` uses a dual witness. `Degree/ComputedTable.lean:45,67,78,90–101` relates this to actual computed tables. The bound applies to expectations over the joint experiment, with |A(t,b)| ≤ 1 for **all** inputs.
2. `Parameters.lean:34–38` requires every **nonzero** parity of the pad to involve at least 3ℓ key bits. `ToParity.lean:55–87` uses this and positive length. `ToPermutation.lean:101–106` has explicit shape, weight, boundedness and correlation hypotheses. Its conclusion is a reduction whose premises are discharged later.
3. `Security.lean:61–80` is conditional on `NoPredictor`, space for the gate overhead and an error inequality. `Security/Boolean.lean:28–49` and `Security/Quantum.lean:101–117,139–178` implement the two circuit models. `Security/HardLength.lean:66–100` supplies a suitable layout. At `Security.lean:99–124`, the proof uses `permuting_is_expensive 3`, obtains δ before arity, and discharges the correlation and gate inequalities. The companion export is a theorem at `C/Main.lean:30`.
4. `Main.lean:18–26` applies security to the same family produced by the size theorem. `Main.lean:56–75` uses half the tradeoff exponent. Rounding ℓ up weakens neither the advertised gate bound nor the advertised error bound. In this derivation the exponent is δ/1600, with δ itself existential. No numerical security parameter is extracted.

## Modeling choices and disclosure

| What must be understood | Where it is specified and how it affects the claim |
|---|---|
| Circuit cost | `tex/model.tex:4–15`, `Definitions.lean:19–46`. Each Boolean gate computes any binary truth table. Honest size charges all three netlists, both coin lengths, both keys, message and ciphertext. The adversary is charged gates only. Fixed wiring and descriptions are free in this cost, as `tex/limits.tex:10` explains. `S/shared/Shared/Complexity/Definitions/Netlist.lean:16–31` evaluates a forward or self reference as zero. Replacing it by a constant gives the same values at the same gate count by induction on gate index. |
| Uniformity | `Definitions.lean:36–42`, `Statements.lean:8–10`, `S/shared/Shared/Complexity/Definitions/Encoding.lean:119–123` and `S/shared/Shared/Complexity/Definitions/PolyTime.lean:19–25`. The generator is a Turing machine with unary size inputs and encoded circuits as outputs. Its polynomial running time is separate from the n budget. Noncomputable Lean definitions describe mathematical objects. They do not supply production code. |
| Game | `tex/model.tex:10–19`, `Definitions.lean:61–102`, `S/shared/Shared/Probability/Definitions.lean:131–137`. The bit and both coin strings are jointly uniform on a finite product. The chooser sees the public key before choosing both messages. The guesser receives its retained state and one ciphertext. Classical circuits are deterministic with free nonuniform constants. Fixing independent coins suffices for a success upper bound by averaging. No decryption oracle, signing idealization, or random oracle is present. |
| Advantage | `Definitions.lean:93–102,137–147`. The test uses success minus 1/2 and a non-strict upper bound. `Sanity.lean:160–197` supplies equal-cost message swaps negating the advantage. The signed test therefore also controls absolute advantage for both models. `Guessing.lean:17–19` is a sanity check with explicit correctness, size and error hypotheses. |
| Quantum resources | `Definitions.lean:104–141`, `S/shared/Shared/Quantum/Definitions/Circuits.lean:41,64–76`. Finite ancillary registers of arbitrary length, input-independent normalized advice, classical messages, joint probabilities and fixed-arity unitary gates. `Sanity.lean:22–24,110–111` checks normalization and Boolean simulation. `Statements/Channels.lean:29–36,62–64` and `Channels.lean:18–22,87–90` allow mixed advice and channels via arity 3k. `C/Definitions/Wires.lean:23–40` enforces causality and one use of quantum wires. `Statements/Wires.lean:18–33` enforces the two phases. `Wires.lean:46,99–111` goes through arity 4 channels and arity 12 unitaries. The arity changes, with no increase of gate budget or advantage. See `lean/README.md:45`. |
| Standard designs and limitations | `lean/README.md:46–50`, `Statements/Construction.lean:33–44`. Security quantifies over families eventually implementing standard designs. Existence of **one** polynomial-time, small, correct implementation is separate. Arbitrarily padded implementations are not all promised the size bound. The RAM, reuse and sorting qualifications are stated explicitly. |
| Trust | `lean/project.json:2–12` lists the two dependencies and five trusted module prefixes. These identify definitions to read for meaning. They are not five assumed propositions. `S/README.md:13–20` and `tex/lean.tex:16` discuss ordinary foundations. “Nothing assumed” is supportable as absence of an additional cryptographic assumption or ideal oracle. Lean's kernel, foundational axioms and adequacy of definitions remain relevant. |

## Verified discrepancy and simplification review

**Low severity, documentation only.** The comment at `Main.lean:30` describes ⌈n/log₂ n⌉ as the least ℓ with 2ⁿ ≤ n^ℓ. There is no such ℓ at n = 1 because 2 > 1^ℓ for every natural ℓ. Lean's total real division makes the displayed length zero there. The two checks `one_length` and `noLeast` at [Scope.lean](Scope.lean) lines 5040–5041 establish both facts. [EdgeCases.lean](EdgeCases.lean) also checks the impossibility independently using only Std. Qualify the sentence with **for n ≥ 2**. The actual theorem at lines 31–34 states polynomial-time computability. It does not assert this least-element characterization, and `main_theorem` uses only large n.

**No verified gap in the security conclusion or vacuous main hypothesis was found.** The conditional results above are distinguished from the unconditional existence result. The inspection covers the published limitation statements and checks their proof dependencies. No new cryptanalytic attack was developed.

**Simplification.** The apparent repeats at `Main.lean:61–66` and `Sanity.lean:203–208` are candidates for sharing the eventual-ratio argument. The latter currently imports the former. Moving the helper earlier could remove repeated filter reasoning, but the main proof still needs the quantitative lower bound to compare budgets. Similarly `Wires.lean:107–111` already specializes the main theorem directly. I found no verified dramatic shortening of the core proof. The small supplementary proofs in [Bridge.lean](Bridge.lean) check consequences without changing the note.

## Verification method and command evidence

I ran the tools on copies under the results directory. The final [source status](git-status.log) from `git status --porcelain -- .` at the audited note was empty. The before and after [inventory](inventory.final.log) comparisons also verified every copied Lean source against the original. The matching toolchain came from `lean/lean-toolchain:1`. The first Lake run on the copy failed during dependency acquisition before elaborating the target. The local package set under `<local_path>` matched all nine revisions in `S/../lake-manifest.json:4–88`, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`. I used its precompiled artifacts. This check did not independently rebuild Lean or Mathlib.

### Build and replay

The recommended checker at `lean/README.md:54` targets Linux per `S/README.md:82–91`. On macOS the original Python driver stopped while raising a resource limit. The only edit to the **copied** `S/build.py:34–35` was a `try/except ValueError` around that operation. The Lean sources, the checker functions and `S/tools/Replay.lean` were unchanged. The copied driver uses one Lean process per file with explicit imports and strict elaboration flags. [check_local.py](check_local.py) calls the repository's checker functions, compiling the independent statements first, retaining them, and scheduling the targets in groups. Both runs share the file-locked build cache. This differs from invoking an unmodified Linux `check.py` end to end.

The following commands reproduce the main operations from the results directory under Bash. The two builds can also run sequentially. The check scripts record return codes in their logs.

```bash
source ./environment.sh
(cd "$p" && lake env lean UnconditionalEncryption/Main.lean)
# Offline path using the pinned packages
python3 inventory.py
(cd "$s/lean" && JOBS=3 python3 build.py unconditional-pke)
bash check_local.sh
lean EdgeCases.lean
bash scope.sh
bash verify.sh
```

The preliminary [Scope.lean](Scope.lean) combines 46 modules with selected lemmas from `Main.lean:36–53` and `Sanity.lean:202–208`. It supplies independent arithmetic and nonvacuity tests. Its axiom lines for `MainTheorem` and `Tradeoff` concern the **definitions**. The separate [Axioms.lean](Axioms.lean) imports compiled modules and queries the **proofs**, including all theorem and step names in `lean/project.json`. The extra [Bridge.lean](Bridge.lean) imports the original compiled modules.

### Source scan

[Inventory](inventory.log) records 78 files with 8,245 lines and 496 lines beginning theorem declarations after simple attribute and visibility handling. It separately records 202 shared and 176 companion modules. The [scan](inventory.py) removes comments and strings, scans tokens and compares source bytes with the originals. It found zero local occurrences of `#print axioms`, `sorry`, `sorryAx`, `admit`, `axiom`, `opaque`, `native_decide`, `partial`, `unsafe` or `+native`. The checker also screened for compiler-trust escapes and prohibited commands at `S/check.py:26–35,112–120`. The only local options raised instance-search or exponentiation thresholds. The `decide +kernel` sites at `Example.lean:47`, `Sanity.lean:267` and `Attack/RAM/Keys.lean:171–172` use kernel reduction.

Of the requested tokens, only `partial` occurred in the imported project sources. The 41 occurrences are recursive metaprogram helpers. They are relevant to elaboration and do not by themselves introduce logical axioms. [closure.tsv](closure.tsv) lists each line.

| Imported module | Lines containing `partial` |
|---|---|
| `S/shared/Shared/Complexity/PolyTime/Calculus/Tactic.lean` | 146, 155, 167, 228, 269 |
| `S/shared/Shared/Complexity/PolyTime/Calculus/Tagged.lean` | 95 |
| `S/shared/Shared/Complexity/PolyTime/Machine/Poly.lean` | 85 |
| `S/shared/Shared/Complexity/PolyTime/Tactic.lean` | 68, 94, 147, 180 |
| `S/shared/Shared/LinearAlgebra/GrowthTactic.lean` | 93, 149, 211, 236, 254, 418, 432, 434, 441, 446, 495, 501, 527, 563, 567, 571, 577, 582, 597, 617 |
| `C/Gates/Tactic.lean` | 45, 81, 96, 104, 125, 150, 156, 173, 185, 225 |

### What the additional checks establish

* [Bridge.lean](Bridge.lean) lines 8–10 derive nonvacuity from the actual imported theorem. Lines 14–20 keep the very same family as a witness to both `IsTheConstruction` and `HasGap`. Lines 23–30 package the Boolean and paper-wire guarantees together for the same scheme, exponent and lengths. Lines 33–45 turn the signed security definitions into absolute-advantage bounds without spending gates. All five proofs checked, with only the standard three axioms.
* The independent statement build compiled 13 project definition or statement modules and 26 library modules. Replay added 6,897 declarations for `main_theorem`. A later “0 declarations replayed” means its dependencies and proof were already available in that group's replay environment. The checker still tests the named theorem and its type at `S/tools/Replay.lean:305–326`.
* [Diagnostics](diagnostics.log) contain 11 warnings in eight dependency files, ten deprecations and one missing doc string. The note's 78 compilation logs contained no warnings under the driver’s flags.

### Selected literal output

[lake.log](lake.log)

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
exit=1
```

[limits.log](limits.log)

```text
ValueError: current limit exceeds maximum limit
```

[inventory.log](inventory.log)

```text
note files 78 lines 8245
closure 456 Counter({'Shared': 202, 'Superlinear': 176, 'UnconditionalEncryption': 78})
UnconditionalEncryption tokens {}
All copied Lean source bytes in closure match original.
```

[build.log](build.log)

```text
built 456 of 456 modules
exit=0
```

[check_local.log](check_local.log)

```text
preflight ok 456 modules 39 trusted/library
TRUSTED 13 files, 1083 lines
LIBRARY 26 files, 3075 lines
PASS UnconditionalEncryption.broken_by_circuits : UnconditionalEncryption.BrokenByCircuits (1438 declarations replayed)
PASS UnconditionalEncryption.exponent_at_most : UnconditionalEncryption.ExponentAtMost (43 declarations replayed)
PASS UnconditionalEncryption.reuse_closes_the_gap : UnconditionalEncryption.ReuseClosesTheGap (82 declarations replayed)
PASS UnconditionalEncryption.starting_size : UnconditionalEncryption.StartingSize (3 declarations replayed)
PASS UnconditionalEncryption.broken_by_RAM : UnconditionalEncryption.BrokenByRAM (801 declarations replayed)
DONE bad=0
GROUP attacks 6a934f21ca2408f0 passed
PASS UnconditionalEncryption.channels_add_no_power : UnconditionalEncryption.ChannelsAddNoPower (298 declarations replayed)
DONE bad=0
GROUP channels 0e338a17bdd5ef4c passed
PASS UnconditionalEncryption.main_theorem : UnconditionalEncryption.MainTheorem (6897 declarations replayed)
PASS UnconditionalEncryption.tradeoff : UnconditionalEncryption.Tradeoff (0 declarations replayed)
PASS UnconditionalEncryption.lower_bound_is_unavoidable : UnconditionalEncryption.LowerBoundIsUnavoidable (326 declarations replayed)
PASS UnconditionalEncryption.key_defeats_low_degree : UnconditionalEncryption.KeyDefeatsLowDegree (10 declarations replayed)
PASS UnconditionalEncryption.few_lookups_are_cheap : UnconditionalEncryption.FewLookupsAreCheap (8 declarations replayed)
PASS UnconditionalEncryption.construction_is_small : UnconditionalEncryption.ConstructionIsSmall (0 declarations replayed)
PASS UnconditionalEncryption.construction_is_secure : UnconditionalEncryption.ConstructionIsSecure (0 declarations replayed)
DONE bad=0
GROUP main 3f13f1a8d457a773 passed
CONTROL the wrong proof was rejected
CONTROL the theorem restated as True was rejected
PASS UnconditionalEncryption.wires_add_no_power : UnconditionalEncryption.WiresAddNoPower (521 declarations replayed)
DONE bad=0
GROUP wires 961b9c8fd1b61ba0 passed
CONTROL the ill-typed definition was rejected
all groups and controls passed
exit=0
```

[Axioms.log](Axioms.log)

```text
'UnconditionalEncryption.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.tradeoff' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.construction_is_secure' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.main_theorem_for_wires' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.tradeoff_for_wires' depends on axioms: [propext, Classical.choice, Quot.sound]
'Superlinear.guessing_is_hard' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

[Bridge.log](Bridge.log)

```text
'Audit.nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.sameConstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.bothModels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.absoluteBoolean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.absoluteQuantum' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

[edge.log](edge.log)

```text
'noLengthAtOne' depends on axioms: [propext, Quot.sound]
'firstIndex' does not depend on any axioms
'toyCounts' does not depend on any axioms
[13]
exit=0
```

[scope.log](scope.log)

```text
'UnconditionalEncryption.range_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.one_length' depends on axioms: [propext, Classical.choice, Quot.sound]
'UnconditionalEncryption.noLeast' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

[finish.log](finish.log)

```text
Current compiled artifacts verified for 456 modules.
All 78 note modules included.
```

The [module diagnostics](diagnostics.log) preserve compiler messages separately. The build driver suppresses most lint checks, so a successful typecheck does not imply a warning-free source tree. The [full replay log](check_local.log) distinguishes a named statement match (`PASS`) from replay of a lemma stated alongside its proof (`PROOF-ONLY`). The latter does not independently certify that the lemma has the paper’s intended meaning. No external kernel implementation was used.

## Exact signatures and hypotheses

Each declaration below is in `UnconditionalEncryption`. These are the literal source headers through the last token of the type. Names inside the code blocks use the file’s open namespaces. The proposition bodies that follow retain the original binders. See `Axioms.log` for Lean’s elaborated types, including the intermediate steps in `lean/project.json:34–60,78–84,96–98,110–115`.

### Principal statements

`Main.lean:56`

```lean
theorem main_theorem : MainTheorem
```

`Main.lean:18`

```lean
theorem tradeoff : Tradeoff
```

`Unavoidable.lean:70`

```lean
theorem lower_bound_is_unavoidable : LowerBoundIsUnavoidable
```

`Degree.lean:66`

```lean
theorem key_defeats_low_degree : KeyDefeatsLowDegree
```

`Lookups.lean:45`

```lean
theorem few_lookups_are_cheap : FewLookupsAreCheap
```

`Size.lean:62`

```lean
theorem construction_is_small : ConstructionIsSmall
```

`Security.lean:99`

```lean
theorem construction_is_secure : ConstructionIsSecure
```

`Statements.lean:19–23`

```lean
def MainTheorem : Prop :=
  ∃ c > (0 : ℝ), ∃ S : ∀ n : ℕ, Scheme ⌈n / logb 2 n⌉₊, PolyTime S ∧ ∀ arity, ∀ᶠ n : ℕ in atTop,
    (S n).size ≤ n ∧ (S n).PerfectlyCorrect ∧
    (S n).Secure (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n))) ∧
    (S n).QuantumSecure arity (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n)))
```

`Statements.lean:29–30`

```lean
def ForLargeRatios (P : ℕ → ℕ → Prop) : Prop :=
  ∃ R₀ : ℝ, ∀ n ℓ : ℕ, R₀ ≤ n / ℓ → n / ℓ ≤ logb 2 n → P n ℓ
```

`Statements.lean:33–38`

```lean
structure HasGap (S : ∀ _n ℓ : ℕ, Scheme ℓ) (c : ℝ) : Prop where
  polyTime : PolyTime fun a : ℕ × ℕ => S a.1 a.2
  size_le : ForLargeRatios fun n ℓ => (S n ℓ).size ≤ n
  correct : ForLargeRatios fun n ℓ => (S n ℓ).PerfectlyCorrect
  secure : ForLargeRatios fun n ℓ => (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)
  quantumSecure : ∀ arity, ForLargeRatios fun n ℓ => (S n ℓ).QuantumSecure arity ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)
```

`Statements.lean:42`

```lean
def Tradeoff : Prop := ∃ S, ∃ c > 0, HasGap S c
```

`Statements.lean:49–51`

```lean
def LowerBoundIsUnavoidable : Prop :=
  ∀ (ℓ : ℕ → ℕ) (S : ∀ n, Scheme (ℓ n)), PolyTime S → ∃ L ∈ NP, ∀ n T : ℕ,
    0 < ℓ n → (S n).size ≤ n → (S n).PerfectlyCorrect → (S n).Secure T (1 / 4) → ¬InSize .binary (atLength L n) T
```

`Statements/Construction.lean:21–24`

```lean
def KeyDefeatsLowDegree : Prop :=
  ∀ (P : Protocol) (h d : ℕ), P.IsStandard h → 256 * d < P.N → ∀ A : P.Transcript → P.Table → ℝ,
    (∀ t b, |A t b| ≤ 1) → (∀ t, Cube.DegreeLE (A t) d) →
    |(unif (P.Table × P.Coins)).ex fun (b, ω) => A (P.transcript b ω) b * bitSign (P.key b ω)| ≤ 1 / 16
```

`Statements/Construction.lean:28–30`

```lean
def FewLookupsAreCheap : Prop :=
  ∃ C : ℕ, ∀ v w q : ℕ, 1 ≤ v → q * v ^ 5 ≤ 2 ^ v →
    HasCirc (fun ((database, address) : (Str v → Str w) × (Fin q → Str v)) i => database (address i)) (C * (2 ^ v * w))
```

`Statements/Construction.lean:33`

```lean
def IsTheConstruction (S : ∀ _n ℓ : ℕ, Scheme ℓ) : Prop := ∃ c₀, ForLargeRatios fun n ℓ => (S n ℓ).IsStandard c₀ n
```

`Statements/Construction.lean:37–39`

```lean
def ConstructionIsSmall : Prop :=
  ∃ S, IsTheConstruction S ∧ (PolyTime fun a : ℕ × ℕ => S a.1 a.2) ∧
    ∃ C, ForLargeRatios fun n ℓ => (S n ℓ).size ≤ n ∧ (S n ℓ).size ≤ C * (S n ℓ).pkLength ∧ (S n ℓ).PerfectlyCorrect
```

`Statements/Construction.lean:42–44`

```lean
def ConstructionIsSecure : Prop :=
  ∃ c > (0 : ℝ), ∀ S, IsTheConstruction S → ∀ arity, ForLargeRatios fun n ℓ =>
    (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ) ∧ (S n ℓ).QuantumSecure arity ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)
```

`Definitions.lean:45–46`

```lean
def size : ℕ :=
  gates S.gen + gates S.enc + gates S.dec + S.genCoins + S.encCoins + S.pkLength + S.skLength + ℓ + S.ctLength
```

`Definitions.lean:62–65`

```lean
def PerfectlyCorrect : Prop := ∀ x m y, S.decrypt (S.secretKey x) (S.encrypt (S.publicKey x) m y) = m

/-- The coins of the IND-CPA game: the bit that selects the message, and the coins of key generation and of encryption. -/
def game : Law (F2 × Str S.genCoins × Str S.encCoins) := unif _
```

`Definitions.lean:94–97`

```lean
def advantage : ℝ :=
  (S.game.pr fun (β, x, y) =>
    let pk := S.publicKey x
    A.output pk (S.encrypt pk (A.message pk β) y) = β) - 1 / 2
```

`Definitions.lean:102`

```lean
def Scheme.Secure (S : Scheme ℓ) (T ε : ℝ) : Prop := ∀ A : BooleanAdversary S, A.size ≤ T → A.advantage ≤ ε
```

`Definitions.lean:138–141`

```lean
def advantage : ℝ :=
  (S.game.ex fun (β, x, y) =>
    let pk := S.publicKey x
    ∑ m, A.prob pk m (S.encrypt pk (m β) y) β) - 1 / 2
```

`Definitions.lean:146–147`

```lean
def Scheme.QuantumSecure (S : Scheme ℓ) (arity : ℕ) (T ε : ℝ) : Prop :=
  ∀ A : QuantumAdversary S arity, A.size ≤ T → A.advantage ≤ ε
```
### Published limits

`Attack/Circuits.lean:79`

```lean
theorem broken_by_circuits : BrokenByCircuits
```

`Attack/Circuits.lean:95`

```lean
theorem exponent_at_most : ExponentAtMost
```

`Attack/Reuse.lean:40`

```lean
theorem reuse_closes_the_gap : ReuseClosesTheGap
```

`Attack/StartingSize.lean:14`

```lean
theorem starting_size : StartingSize
```

`Attack/RAM.lean:106`

```lean
theorem broken_by_RAM : BrokenByRAM
```

`Statements/Attacks.lean:15–19`

```lean
def BrokenByCircuits : Prop :=
  ∀ S, IsTheConstruction S → ∃ C : ℝ, ForLargeRatios fun n ℓ =>
    let S := S n ℓ
    ∃ eve : Netlist (Fin S.pkLength ⊕ Fin S.ctLength) (Fin ℓ), gates eve ≤ C * (n / ℓ) ^ (1 / 400 : ℝ) * n ∧
      ∀ x m y, eve.run (Sum.elim (S.publicKey x) (S.encrypt (S.publicKey x) m y)) = m
```

`Statements/Attacks.lean:22–23`

```lean
def ExponentAtMost : Prop :=
  ∀ S, IsTheConstruction S → ∀ c > (1 / 400 : ℝ), ForLargeRatios fun n ℓ => ¬(S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 4)
```

`Statements/Attacks.lean:28–35`

```lean
def ReuseClosesTheGap : Prop :=
  ∀ S, IsTheConstruction S → ∃ C : ℝ, ForLargeRatios fun n ℓ =>
    let S := S n ℓ
    ∃ (t : ℕ) (prepare : Netlist (Fin S.pkLength) (Fin t)) (decrypt : Netlist (Fin t ⊕ Fin S.ctLength) (Fin ℓ)),
      (∀ x m y, decrypt.run (Sum.elim (prepare.run (S.publicKey x)) (S.encrypt (S.publicKey x) m y)) = m) ∧
      ∀ E : Netlist (Fin S.pkLength ⊕ Fin ℓ ⊕ Fin S.encCoins) (Fin S.ctLength),
        (∀ x m y, E.run (Sum.elim (S.publicKey x) (Sum.elim m y)) = S.encrypt (S.publicKey x) m y) →
        gates prepare ≤ C * (n / ℓ) ^ (1 / 400 : ℝ) * gates E ∧ (n / ℓ : ℝ) ^ (1 / 20 : ℝ) * gates decrypt ≤ gates E
```

`Statements/Attacks.lean:38–39`

```lean
def StartingSize : Prop :=
  ∀ n ℓ w : ℕ, n / ℓ ≤ Real.logb 2 n → 1 < w → IsWordLength n ℓ (maxWordLength n ℓ) w → 2 ^ 5200 ≤ Real.logb 2 n
```

`Statements/RandomAccess.lean:54–59`

```lean
def BrokenByRAM : Prop :=
  ∃ program : WordRAM.Program, ∀ c₀, ∃ C, ForLargeRatios fun n ℓ =>
    ∀ D : Design ℓ, D.IsStandard c₀ n (maxWordLength n ℓ) → len D.PublicKey ≤ n ∧
    ∀ pad : Netlist (Fin D.k) (Fin ℓ), gates pad ≤ c₀ * ℓ → (∀ κ, pad.run κ = D.G *ᵥ κ) →
    ∀ x m γ, program.Outputs (C * Nat.log 2 n) (D.input pad (D.publicKey x) (D.encrypt (D.publicKey x) m γ)) []
      (words m) (C * len D.PublicKey)
```
### Channels

`Channels.lean:87`

```lean
theorem channels_add_no_power : ChannelsAddNoPower
```

`Statements/Channels.lean:62–64`

```lean
def ChannelsAddNoPower : Prop :=
  ∀ (ℓ arity : ℕ) (S : Scheme ℓ) (T ε : ℝ), S.QuantumSecure (3 * arity) T ε →
    ∀ A : ChannelAdversary S arity, A.size ≤ T → A.advantage ≤ ε
```
### Wires and paper formulations

`Wires.lean:99`

```lean
theorem wires_add_no_power : WiresAddNoPower
```

`Wires.lean:107–108`

```lean
theorem main_theorem_for_wires : ∃ c > (0 : ℝ), ∃ S : ∀ n : ℕ, Scheme ⌈n / logb 2 n⌉₊, PolyTime S ∧ ∀ᶠ n : ℕ in atTop,
    (S n).size ≤ n ∧ (S n).PerfectlyCorrect ∧ (S n).WiredSecure (n * logb 2 n ^ c) (2 ^ (-(n / logb 2 n)))
```

`Wires.lean:116–118`

```lean
theorem tradeoff_for_wires : ∃ c > (0 : ℝ), ∃ S : ∀ _n ℓ : ℕ, Scheme ℓ, (PolyTime fun a : ℕ × ℕ => S a.1 a.2) ∧
    ∀ᶠ n : ℕ in atTop, ∀ ℓ : ℕ, n / logb 2 n ≤ ℓ → ℓ ≤ c * n → (S n ℓ).size ≤ n ∧ (S n ℓ).PerfectlyCorrect ∧
      (S n ℓ).Secure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ) ∧ (S n ℓ).WiredSecure ((n / ℓ) ^ c * n) (1 / 2 ^ ℓ)
```

`Statements/Wires.lean:56`

```lean
def Scheme.WiredSecure (S : Scheme ℓ) (T ε : ℝ) : Prop := ∀ A : WiredAdversary S, A.size ≤ T → A.advantage ≤ ε
```

`Statements/Wires.lean:60`

```lean
def WiresAddNoPower : Prop := ∀ (ℓ : ℕ) (S : Scheme ℓ) (T ε : ℝ), S.QuantumSecure 12 T ε → S.WiredSecure T ε
```

### Imported lower bound


`LowerBound.lean:13`

```lean
theorem permuting_is_expensive : Superlinear.GuessingIsHard := Superlinear.guessing_is_hard
```

The next two files are under `<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear`.

`<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean:46–50`

```lean
structure NoPredictor (k t w κ : ℕ) (ε : ℝ) : Prop where
  boolean : ∀ (labels : Lists t w (2 * w)) (guess : _ → F2), HasCirc guess (κ * (t * w * 2 ^ w)) →
    meanCorrelation labels (fun x => bitSign (guess x)) < ε
  quantum : ∀ (labels : Lists t w (2 * w)) (guess : _ → Law F2), HasQuantumCirc k guess (κ * (t * w * 2 ^ w)) →
    meanCorrelation labels (fun x => (guess x).ex bitSign) < ε
```

`<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Statements.lean:55–58`

```lean
def GuessingIsHard : Prop :=
  ∀ K : ℕ, ∃ δ > (0 : ℝ), ∀ k, ∀ᶠ p : ℕ in atTop, ∃ d w : ℕ,
    d.isPowerOfTwo ∧ w.isPowerOfTwo ∧ (p : ℝ) ^ δ ≤ d ∧ d ≤ w ∧ w ≤ p ∧
    ∀ t : ℕ, t.isPowerOfTwo → NoPredictor k t w (d ^ K) (2 ^ (-(t * 2 ^ w / d) : ℝ))
```

`<repo>/notes/000139-p-needs-superlinear-circuits/lean/Superlinear/Main.lean:30`

```lean
theorem guessing_is_hard : GuessingIsHard := guessingIsHard_of_quantum quantum_predictor_bound
```
