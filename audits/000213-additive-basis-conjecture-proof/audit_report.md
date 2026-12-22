# Lean 4 claim-vs-proven audit · 000213

**Verdict — all 21 listed results pass, including the additive basis theorem.** The copied Lean sources compiled, and the main statement matches the promised subset sums with multiplicity in every dimension over the integers modulo a prime power. I found one false general-ring reading of a helper's documentation and two qualifications to the README's informal explanation. None invalidates a theorem. This is a combinatorics note. It makes no cryptographic security, hardness, or protocol claim.

## Scope and source locations

- Source root `<repo>/notes/000213-additive-basis-conjecture-proof`, repository commit `a9d52cd52f439085d5bcb306a8c318cd258878e9`. All note paths below are relative to this root. Within the proof review, short Lean paths are relative to `lean/AdditiveBases/`.
- Shared root `<repo>/notes/000017-index-of-encryption-and-complexity-notes`. The note points to it in `lean/lakefile.toml:1–6`.
- Evidence root `<audit_root>/megaswarm/000213-additive-basis-conjecture-proof/results`. All audit scripts, generated Lean files, copies, compiled modules and logs are here.
- [Inventory](inventory.txt) covers 44 files, including 23 Lean files and 2,462 Lean lines. There is **no SOUNDNESS.md**. The relevant disclosures are in `lean/README.md:3–14,32–48`. I read both READMEs and compared the proof with the TeX sources assembled by `tex/main.tex:6–14`. [SHA-256 verification](integrity.log) and the matching file list confirm the source stayed unchanged.

## What Lean proves

**The main quantifiers matter.** In `README.md:5–11` and `tex/intro.tex:5–17` the number of bases is independent of dimension. In `Conjecture.lean:150–161`, the prime case takes the witness `2 * (p - 1)` before introducing the dimension. The stronger result uses `IsPrimePow q` over `ZMod q`. It includes dimension zero, where there is just the zero target. For positive dimensions the standard basis supplies actual inputs. The integer-matrix formulation in `Sanity.lean:17–29` covers every integer matrix family with determinants indivisible by p and every target modulo p^m, with m nonzero.

```lean
theorem AdditiveBases.additive_basis_conjecture : AdditiveBases.AdditiveBasisConjecture
theorem AdditiveBases.union_of_bases : AdditiveBases.UnionOfBases
```

The following definitions in `Definitions.lean:15–24` and `Statements.lean:15–20` fix the meaning of these signatures.

```lean
def IsAdditiveBasis {Γ : Type*} [AddCommGroup Γ] (B : Multiset Γ) : Prop :=
  ∀ g : Γ, ∃ U ≤ B, U.sum = g
def pool {R : Type*} [CommRing R] {n k : ℕ} (b : Fin k → Basis (Fin n) R (Fin n → R)) : Multiset (Fin n → R) :=
  ∑ i, ∑ j, {b i j}
def BasesSuffice (R : Type*) [CommRing R] (n k : ℕ) : Prop :=
  ∀ b : Fin k → Basis (Fin n) R (Fin n → R), IsAdditiveBasis (pool b)
def AdditiveBasisConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ n : ℕ, BasesSuffice (ZMod p) n c
def UnionOfBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → BasesSuffice (ZMod q) n (2 * (q - 1))
```

`Background/Families.lean:13–35,65–81,94–104` numbers multiset occurrences, combines disjoint index sets and converts invertible matrices to bases. `Limits.lean:15–27` proves the equivalence with natural coefficients at most one for each pair of indices. Repeated vectors remain available separately. An occurrence cannot be reused. The target may be zero and the subset may be empty.

### Claim inventory

All 21 rows are proved. The appendix gives each exact proposition, proof declaration, and axiom output location. The five other numbered results have a separate table below.

| Claim in the note | Formal result in `AdditiveBases` | Scope checked |
|---|---|---|
| `README.md:5–9`, `tex/intro.tex:9–11` | `additive_basis_conjecture` | Every prime has a uniform bound for all dimensions. |
| `README.md:9–11`, `tex/intro.tex:15–17` | `union_of_bases` | Any 2(q−1) bases over ℤ/qℤ for a prime power q suffice. |
| `README.md:7`, `tex/intro.tex:7` | `equal_bases` | For q ≥ 2, n ≥ 1, exactly k ≥ q−1 copies suffice. This also explains the factor-two comparison in `tex/abstract.tex:2`. |
| `tex/intro.tex:19` | `fails_over_other_fields` | In positive dimension no k works universally over a finite field of nonprime order with binary coefficients. Repeating the standard basis witnesses failure. |
| `tex/intro.tex:19` | `bases_over_finite_fields` | With zero and a fixed prime-field basis as coefficients, 2(p−1)α bases work in degree α. |
| `tex/intro.tex:23`, `lean/README.md:40` | `orientations` | 2(p−1) edge-disjoint connected spanning subgraphs suffice for prescribed out-degrees summing to the edge count modulo p. |
| `README.md:43`, `tex/open.tex:4` | `lower_bound` | For all odd q ≥ 3 and n ≥ 2, some q−1 bases miss a target. |
| `tex/open.tex:4–7` | `least_constant` | For odd prime p, the least uniform c lies between p and 2(p−1), inclusive. |
| `README.md:43`, `tex/open.tex:15–19` | `olson_fails_modulo_six` | Every power of X¹−1 in 𝔽ₚ[ℤ/6ℤ] is nonzero for every prime p. The uniform-basis question for 6 remains separate. |
| `tex/groups.tex:5–7` | `union_of_generating_sets` | Finite abelian group, exponent dividing prime power q, 2(q−1) generating multisets. Coverage survives erasing any one occurrence. |
| `tex/groups.tex:10–14` | `davenport_well_defined` | A cyclic decomposition exists and all decompositions give the same sum of orders minus one per summand for finite abelian p-groups. |
| `tex/groups.tex:16–18` | `criterion_by_subgroups` | At least 2d(Γ/H)−1 occurrences outside every proper subgroup suffice. |
| `tex/forms.tex:7–9` | `products_of_linear_forms` | In characteristic p with q=p^k, the outside count 2(q−1)codim(W)−1 gives a product of (q−1)n forms with nonzero coefficient at all exponents q−1. |
| `tex/forms.tex:3,11` | `bases_contain_full_product` | The coefficient conclusion holds for 2(q−1) bases of linear forms. |
| `tex/consequences.tex:5–17` | `small_additive_bases` | A single additive submultiset of size ≤ (q−1)n works for every target over ℤ/qℤ. |
| `tex/consequences.tex:19` | `small_additive_bases_sharp` | For equal bases and q ≥ 2 any such submultiset needs at least (q−1)n occurrences. |
| `README.md:47–48`, `tex/consequences.tex:25–30` | `nonzero_permanent` | 2(p−1) invertible matrices over a field of characteristic p, with each row repeated p−1 times, admit (p−1)n distinct column positions giving nonzero permanent. |
| `tex/consequences.tex:37–43` | `coefficient_sets` | Nonempty lists over ℤ/pℤ with weighted outside count at least 2(p−1)codim(W)−1 suffice. Each weight is list size minus one. |
| `tex/consequences.tex:53` | `bases_with_coefficient_sets` | Lists of size ≥ s suffice with k(s−1) ≥ 2(p−1). |
| `tex/consequences.tex:53` | `three_bases_nowhere_zero` | For prime p ≥ 5, every target admits all nonzero coefficients on any three bases. |
| `tex/consequences.tex:55–58` | `zero_sum_cycles` | Every arc labeling by (ℤ/pℤ)^n on N ≥ 10pn vertices, n ≥ 1, has a simple directed zero-sum cycle of length ≥ 2. |

### Proof review and remaining numbered results

| Paper | Lean source and name | Hypotheses and conclusion |
|---|---|---|
| Lemma 4.1, `tex/levels.tex:5–17` | `Levels.lean:14–17,37–38,75–115`, `choose_levels` | Finite decidable index set. A relation admitting the empty set, heredity and disjoint union yields admissible levels with a gap, no moves below it and a two-part split above it. Disjointness in the union premise follows from the paper's complement condition. |
| Lemma 5.3, `tex/groups.tex:26–32` | `Conjecture/Olson.lean:146–152`, `olson` | Prime p, finite abelian p-group K, multiset longer than d(K). Its factor product vanishes. |
| Lemma 5.4, `tex/groups.tex:36–42` | `Conjecture/Olson.lean:164–191`, `mul_ne_zero_of_supported` | For such K and an additive homomorphism, a nonzero first factor supported on the kernel and second factor nonzero in the image have nonzero product. |
| Proposition 5.5, `tex/groups.tex:54–75` | `Conjecture.lean:80–89`, `three_parts` | Any finite indexed family in such a group splits into S filling its subgroup and two disjoint remaining parts with nonzero products in the quotient. |
| Lemma 6.2, `tex/forms.tex:21–35` | `LinearForms.lean:19–32,37–51`, `subproductsSpan_of_full_length` | Field of characteristic prime p. A nonzero product in the truncated quotient by A, of length at least (p^k−1)codim(span A), has subproducts spanning that quotient. Take A empty for the paper. |

**Why the argument closes.** `Conjecture/GroupRing.lean:19–35,51–62,75–98` proves the expansion, support implication, period and coset steps of `README.md:15–21`. Cancellation can remove subset sums from the support. Only the implication from support to subset sum is used. `Background/Nilpotent.lean:14–24,38–42,73–84` and `Conjecture/Olson.lean:24–52,72–90,100–141` derive the augmentation ideal bound and attain it on cyclic generators. The infimum in `Definitions.lean:35–36` therefore has a witness and the intended value. `Sanity.lean:81–96` identifies it as the greatest zero-sum-free length.

For the exchanges in `README.md:25–39`, `Levels.lean:42–72,86–125` maximizes a bounded sum and combines alternate levels. `Conjecture.lean:44–55` proves the abstract hypotheses for quotient products. Lines 61–89 lift cosets through disjoint levels, including the offset correction. Lines 96–112 handle a full subgroup separately. Otherwise at least one of two parts has length ≥ d(Γ/H), so `Conjecture/Olson.lean:154–160` covers the quotient. `Conjecture.lean:115–147` derives the required outside counts from the generating sets, allowing the loss of one occurrence by `Background/Families.lean:48–53`. The basis specialization at lines 150–157 proves the exponent and generation conditions internally.

**Extensions.** `LinearForms/Basic.lean:12–36,45–61` establishes the polynomial and codimension models. `LinearForms/Truncated.lean:16–42,47–60` handles grading and Frobenius. `LinearForms/Contraction.lean:65–99,105–126,131–157` proves the substitution and product rules used in `LinearForms.lean:57–86,91–143`. The proof extracts a full product only after descent. `Consequences/SmallBases.lean:34–40,52–72,81–114` reduces modulo p and shows higher terms vanish at full length. `Consequences/Permanents.lean:47–61,66–91` uses injective column selection and the nonvanishing of (p−1)! in characteristic p. `Consequences/Coefficients.lean:13–35,39–86` bounds column multiplicities, applies the Combinatorial Nullstellensatz, and excludes every wrong coordinate value.

`Consequences/Subspaces.lean:11–29` applies the generating-set theorem inside a subspace. `Consequences/FiniteFields.lean:24–55,57–73` chooses multipliers by determinants and derives finiteness from the supplied basis. `Consequences/Orientations.lean:19–37,41–64` uses edge reversals. Parallel edges retain distinct indices. `Consequences/Matchings.lean:70–112,116–128` proves the matching bound with at most five lost vertices per dimension. `Consequences/Cycles.lean:19–35,43–76,79–114,119–149` constructs a path with optional disjoint detours and closes it after canceling its sum. The bound leaves at least 10pn−10(p−1)n = 10n ≥ 3 vertices. `Definitions.lean:54–55` excludes loops through injectivity and length k+2.

## Assumptions, disclosure and scope

**Foundations.** The phrase “Nothing is assumed” at `lean/README.md:10` is accurate in the sense of no added mathematical postulate. The same paragraph lists the three foundational axioms and credits Mathlib. The 21 main results and all 24 designated steps use exactly `propext`, `Classical.choice`, and `Quot.sound`. Across the 172 named theorems, only `IsAdditiveBasis.mono` omits choice. The [scan](scan.log) found no source `#print axioms`, `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `partial`, `unsafe`, custom elaborator or option override in the note or three copied shared files. `Limits.lean:139–140` and `Sanity.lean:41,52,57,63,69,75,109,115,120` use ordinary `decide` or `decide +kernel`. The noncomputable sections concern definitions and classical constructions. No query returned `sorryAx` or a native evaluation axiom.

**Imports and trust.** `lean/project.json:5–8,17–65` designates the definitions and statements as trusted inputs for its checks. They contain the model and propositions, which I inspected and compiled. `Definitions.lean:1` imports Mathlib, and `Statements.lean:1` imports Definitions. Neither imports the proof modules. The finite abelian group structure theorem is used in `Conjecture/Olson.lean:100–103`, the Combinatorial Nullstellensatz in `Consequences/Coefficients.lean:31–32`. The shared dependencies disclosed at `lean/README.md:46` include `Matrix.permanent_submatrix_equiv` and `Matrix.permanent_succ_column` in shared `lean/shared/Shared/LinearAlgebra/Permanent.lean:22,109`, used in `Consequences/Permanents.lean:52,58`. This audit trusts the installed Lean kernel and cached dependency artifacts. It did not rebuild Mathlib from source or independently certify its binary provenance.

**Hypothesis checks.**

- The subgroup and linear forms criteria impose strong sufficient conditions. The note derives them for actual basis pools. The proper-subgroup condition is empty for the trivial group, whose sole element is reached by the empty sum. Proper subspaces in these applications are finite dimensional. In `Statements.lean:91–103`, k=0 permits q=1, a harmless extra case with the empty product and coefficient 1. The main `IsPrimePow` theorem excludes q=1.
- In `Statements.lean:67–70`, decidable equality supports erasure of one occurrence, and finite groups admit it classically. The outside counts include repetitions (`Definitions.lean:28–30`). The separate proof at `Sanity.lean:73–96` checks counts, codimension and the extremal interpretation of d.
- In `Statements.lean:34–37`, the degree-α basis over ℤ/pℤ forces field order p^α. Degree zero cannot furnish such a field basis. `Sanity.lean:136–138` exhibits bases in positive degree. The extra coefficients are essential. For the list version at `Statements.lean:130–146`, prime p and the bound force s ≥ 2. For n > 0, s > p makes the list-size premise impossible, as expected for subsets of ℤ/pℤ. The all-nonzero application actually uses s=p−1.
- The orientation sum constraint is necessary because every edge contributes one tail. `Sanity.lean:101–115` supplies a parallel-edge family and an obstruction for a single edge. `Sanity.lean:118–131` checks 2- and 3-cycles and gives a labeling on (q−1)n vertices with no qualifying cycle. None of these tests replaces a universal proof.
- There is no random oracle, computational adversary, signature model, or security parameter. The proof is existential. `README.md:43` observes possible support size p^n and gives no fast search method. This supplies no running-time lower bound. A full nonzero product really can have that support by `Conjecture/Olson.lean:87–90,154–160` and the period argument at lines 157–160.

**Disclosed omissions.** `lean/README.md:36–42` distinguishes the informal process, a different proof of Theorem 6.1, the fully proved cycle bound, and the orientation threshold. The earlier O(p log n) bound, Yu's p=3 result, and Jafari's p-tree result in `README.md:7,49` are historical attributions. The p-tree comparison, weak 3-flow application, special plane bound and related comparisons in `tex/intro.tex:23–25`, `tex/open.tex:10–18` and `tex/consequences.tex:23,53` were not independently audited as literature claims. Lean proves the four-basis p=3 case by specialization. The note leaves the optimal general bound and mixed-prime moduli open. The formalization claim at `README.md:47–48` is supported for the numbered results and stated extensions.

## Concrete findings and boundary tests

### 1. Helper documentation overstates the conclusion for general rings

**Low severity, documentation only.** `lean/AdditiveBases/Consequences/FiniteFields.lean:12` describes selecting rows to preserve invertibility. The declaration at lines 13–15 actually says

```lean
theorem exists_det_ne_zero {ι τ F : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [CommRing F] {a : ι → τ → F}
    {s : ι → τ → ι → F} (nonzero : (of fun e => ∑ t, a e t • s e t).det ≠ 0) :
    ∃ t : ι → τ, (of fun e => s e (t e)).det ≠ 0
```

Over ℤ use one row and the two candidates [2] and [3] with coefficients −1 and 1. Their combination [1] is invertible. Both choices have nonzero determinant and neither determinant is a unit. [Counterexample.lean:7–23](Counterexample.lean) proves this for every selector and evaluates the determinants. The only application at `FiniteFields.lean:48–55` has `[Field F]` from line 24 and correctly uses `nonzero.isUnit` at line 54. The recommended wording is “If the determinant of the matrix of row combinations is nonzero, some selection of one candidate per row has nonzero determinant.” The broader ring reading is absent from the paper's claims.

### 2. A periodic product needs nonempty support to cover a line

`README.md:15–17` leaves the prior product's nonvanishing implicit. A zero product has every period and covers no point. In the note's own example, multiplying the four-factor product for a,b,c,d by another factor for a still gives zero. [Boundary.lean:6–12](Boundary.lean) proves the period and empty support together using `Sanity.lean:33–36,44–57`. The extra copy of a is allowed by pooling bases. `README.md:21` maintains the nonzero invariant, `tex/idea.tex:13` states it expressly, and `Conjecture/GroupRing.lean:90–98` requires it. This is a qualification to the isolated sentence.

### 3. Counting at the exact threshold

The two capacity bounds in `README.md:39` alone allow equality. For codimension s the lower count is 2(p−1)s and each parity has room for (p−1)s. At p=2 and s=1 both counts can be 1 arithmetically, as checked in [Boundary.lean:14–17](Boundary.lean). This says nothing about whether such a state is reachable. The informal count excludes a gap for **more than** 2(p−1) bases. `tex/idea.tex:101–103` explicitly separates equality. The actual proof allows a gap, takes a full-length product in the quotient, and finishes below the gap. `Levels.lean:75–115` only asserts rest below a gap. No theorem about termination of every unrestricted climb is needed. I found no counterexample to the claimed coverage or to any of the 21 formal results.

## Simplification and independent tests

[ShortProof.lean:1–21](ShortProof.lean) imports only `AdditiveBases.Consequences.SmallBases`. Its dependency chain reaches `Conjecture/Olson.lean` and `LinearForms.lean` without importing `Conjecture.lean`. A target-independent additive submultiset suffices by monotonicity. This shortens the final deduction and supplies an alternative route, while relying on the substantial stronger corollary. It does not replace the generating-set proof.

```lean
theorem via_small : UnionOfBases := by
  intro q n hq b
  obtain ⟨_, le, basis, _⟩ := small_additive_bases q n hq b
  exact basis.mono le
```

The same file derives the prime conjecture and instantiates q=4, n=2 with six standard bases. [finite_checks.py:3–30](finite_checks.py) independently enumerates invertible unordered column pairs by the determinant-unit test and all unordered pools with repetition. Sorting loses no subset sums. A bit mask starts at zero's singleton and unions its old contents with a translation for each occurrence. The enumeration checks finite cases only. It also reproduces the examples of `README.md:19,31–33` and `tex/intro.tex:7`.

## Reproduction and observed command outputs

`lean/lean-toolchain:1` pins Lean 4.34.1. Shared `lakefile.toml:3–18,1014–1017` gives the options, Mathlib revision and library paths. The first attempt used an isolated copy with a reduced Lake configuration under `build/`. The following excerpts are from [build.log](build.log).

```text
$ lean --version
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
$ lake --version
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ lake build AdditiveBases
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
exit=1
```

The successful route uses [check.py](check.py), an audit harness separate from the repository's shared checker. It verifies all nine package Git HEADs against the copied shared manifest, sets LEAN_PATH to the new outputs and cached package libraries, and runs `lake -d <results>/env env lean` in dependency order. `PACKAGES` can override the local cache root. All 23 note Lean files and the three transitive shared Lean files match their sources byte for byte. No prebuilt AdditiveBases or Shared module was needed. I did not run the repository-wide wrapper from `lean/README.md:48`.

Run the following from the evidence root with the original source available. [typecheck.log:1–62](typecheck.log) records the complete commands and exit statuses. [Audit.lean:3–484](Audit.lean) asks for types and axioms of 241 source declarations, including all 172 named theorems. Lines 485–526 print the 21 propositions and recheck the proof terms against them. [declarations.json](declarations.json) maps the queries to source lines. [verified.log](verified.log) indexes the 21 exports and 24 named steps.

```sh
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
src="<repo>/notes/000213-additive-basis-conjecture-proof"
python3 inspect_sources.py "$src"
python3 check.py > typecheck.log
python3 check.py Audit.lean > axioms.log
python3 check.py Counterexample.lean > counterexample.log
python3 check.py Boundary.lean > boundary.log
python3 check.py ShortProof.lean > short.log
python3 finite_checks.py > finite.log
(cd "$src" && shasum -a 256 -c "$OLDPWD/source.sha256") > integrity.log
python3 verify.py
```

### Selected outputs

[typecheck.log](typecheck.log)

```text
exit=0
compiled 26 modules
```

[verified.log](verified.log)

```text
Queries 241 {'propext, Classical.choice, Quot.sound': 233, 'propext, Quot.sound': 5, 'none': 3}
Theorems 172 {'propext, Classical.choice, Quot.sound': 171, 'propext, Quot.sound': 1}
Main 21 {'propext, Classical.choice, Quot.sound': 21}
Steps 24 {'propext, Classical.choice, Quot.sound': 24}
```

[axioms.log](axioms.log)

```text
AdditiveBases.union_of_bases : AdditiveBases.UnionOfBases
'AdditiveBases.union_of_bases' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
AdditiveBases.additive_basis_conjecture : AdditiveBases.AdditiveBasisConjecture
'AdditiveBases.additive_basis_conjecture' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

[counterexample.log](counterexample.log)

```text
'Audit.row_selection' depends on axioms: [propext, Classical.choice, Quot.sound]
(1, [2, 3])
exit=0
```

[boundary.log](boundary.log)

```text
'Audit.empty_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.equality_counts' does not depend on any axioms
exit=0
```

[short.log](short.log)

```text
'Audit.via_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.prime_case' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.mod_four' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

[finite.log](finite.log)

```text
q=2, n=2, unordered bases=3, pools with repeats=6, all cover 4 points
q=3, n=2, unordered bases=24, pools with repeats=17550, all cover 9 points
two-basis example misses [(0, 2)] and the three-basis example covers all points
factor (1, 0) nonzero support [((0, 0), 2), ((1, 0), 1)]
factor (0, 1) nonzero support [((0, 0), 1), ((0, 1), 2), ((1, 0), 2), ((1, 1), 1)]
factor (1, 1) nonzero support [((0, 0), 2), ((0, 1), 1), ((1, 0), 1), ((1, 2), 2), ((2, 1), 2), ((2, 2), 1)]
factor (1, 2) nonzero support []
q=4, n=2, unordered bases=48, pools with repeats=22957480, all cover 16 points
```

## Appendix A. Exact signatures and hypotheses of all 21 exports

Names are fully qualified in the headings. Each block gives the source declaration through its type, followed by its proposition verbatim from `lean/AdditiveBases/Statements.lean`. Proof bodies are omitted. Context is `namespace AdditiveBases` with `open Function Module`. The coefficient-list proposition additionally uses `open Classical in` at line 126. The axiom references point into [axioms.log](axioms.log).

### `AdditiveBases.additive_basis_conjecture`

`lean/AdditiveBases/Conjecture.lean:160` · `lean/AdditiveBases/Statements.lean:15–16` · `axioms.log:360`

```lean
theorem additive_basis_conjecture : AdditiveBasisConjecture

def AdditiveBasisConjecture : Prop :=
  ∀ p : ℕ, p.Prime → ∃ c : ℕ, ∀ n : ℕ, BasesSuffice (ZMod p) n c
```

### `AdditiveBases.union_of_bases`

`lean/AdditiveBases/Conjecture.lean:150` · `lean/AdditiveBases/Statements.lean:19–20` · `axioms.log:358`

```lean
theorem union_of_bases : UnionOfBases

def UnionOfBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → BasesSuffice (ZMod q) n (2 * (q - 1))
```

### `AdditiveBases.equal_bases`

`lean/AdditiveBases/Limits.lean:56` · `lean/AdditiveBases/Statements.lean:24–26` · `axioms.log:728`

```lean
theorem equal_bases : EqualBases

def EqualBases : Prop :=
  ∀ q n k : ℕ, 2 ≤ q → 1 ≤ n → ∀ b : Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    (IsAdditiveBasis (pool fun _ : Fin k => b) ↔ q - 1 ≤ k)
```

### `AdditiveBases.fails_over_other_fields`

`lean/AdditiveBases/Limits.lean:73` · `lean/AdditiveBases/Statements.lean:29–30` · `axioms.log:730`

```lean
theorem fails_over_other_fields : FailsOverOtherFields

def FailsOverOtherFields : Prop :=
  ∀ (F : Type) [Field F] [Fintype F], ¬ (Fintype.card F).Prime → ∀ n k : ℕ, 1 ≤ n → ¬ BasesSuffice F n k
```

### `AdditiveBases.bases_over_finite_fields`

`lean/AdditiveBases/Consequences/FiniteFields.lean:57` · `lean/AdditiveBases/Statements.lean:34–37` · `axioms.log:447`

```lean
theorem bases_over_finite_fields : BasesOverFiniteFields

def BasesOverFiniteFields : Prop :=
  ∀ (p α n : ℕ) (F : Type) [Field F] [Algebra (ZMod p) F], p.Prime → ∀ r : Basis (Fin α) (ZMod p) F,
    ∀ (b : Fin (2 * (p - 1) * α) → Basis (Fin n) F (Fin n → F)) (w : Fin n → F),
      ∃ c : Fin (2 * (p - 1) * α) → Fin n → F, (∀ i j, c i j = 0 ∨ c i j ∈ Set.range r) ∧ ∑ i, ∑ j, c i j • b i j = w
```

### `AdditiveBases.orientations`

`lean/AdditiveBases/Consequences/Orientations.lean:41` · `lean/AdditiveBases/Statements.lean:42–46` · `axioms.log:533`

```lean
theorem orientations : Orientations

def Orientations : Prop :=
  ∀ (p : ℕ) (V E : Type) [Fintype V] [Finite E] (ends : E → Sym2 V), p.Prime →
    ∀ T : Fin (2 * (p - 1)) → Finset E, Pairwise (Disjoint on T) → (∀ i, (SimpleGraph.fromEdgeSet (ends '' T i)).Connected) →
      ∀ d : V → ZMod p, ∑ x, d x = Nat.card E →
        ∃ tail : E → V, (∀ e, tail e ∈ ends e) ∧ ∀ x, d x = Nat.card {e // tail e = x}
```

### `AdditiveBases.lower_bound`

`lean/AdditiveBases/Limits.lean:96` · `lean/AdditiveBases/Statements.lean:51–52` · `axioms.log:737`

```lean
theorem lower_bound : LowerBound

def LowerBound : Prop :=
  ∀ q n : ℕ, Odd q → 3 ≤ q → 2 ≤ n → ¬ BasesSuffice (ZMod q) n (q - 1)
```

### `AdditiveBases.least_constant`

`lean/AdditiveBases/Limits.lean:124` · `lean/AdditiveBases/Statements.lean:55–57` · `axioms.log:739`

```lean
theorem least_constant : LeastConstant

def LeastConstant : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    ∃ c : ℕ, IsLeast {k | ∀ n, BasesSuffice (ZMod p) n k} c ∧ p ≤ c ∧ c ≤ 2 * (p - 1)
```

### `AdditiveBases.olson_fails_modulo_six`

`lean/AdditiveBases/Limits.lean:133` · `lean/AdditiveBases/Statements.lean:60–61` · `axioms.log:741`

```lean
theorem olson_fails_modulo_six : OlsonFailsModuloSix

def OlsonFailsModuloSix : Prop :=
  ∀ p k : ℕ, p.Prime → (.single 1 1 - 1 : AddMonoidAlgebra (ZMod p) (ZMod 6)) ^ k ≠ 0
```

### `AdditiveBases.union_of_generating_sets`

`lean/AdditiveBases/Conjecture.lean:132` · `lean/AdditiveBases/Statements.lean:67–70` · `axioms.log:356`

```lean
theorem union_of_generating_sets : UnionOfGeneratingSets

def UnionOfGeneratingSets : Prop :=
  ∀ (q : ℕ) (Γ : Type) [AddCommGroup Γ] [Finite Γ] [DecidableEq Γ], IsPrimePow q → AddMonoid.exponent Γ ∣ q →
    ∀ A : Fin (2 * (q - 1)) → Multiset Γ, (∀ i, AddSubgroup.closure {g | g ∈ A i} = ⊤) →
      IsAdditiveBasis (∑ i, A i) ∧ ∀ g : Γ, IsAdditiveBasis ((∑ i, A i).erase g)
```

### `AdditiveBases.davenport_well_defined`

`lean/AdditiveBases/Conjecture/Olson.lean:129` · `lean/AdditiveBases/Statements.lean:74–77` · `axioms.log:266`

```lean
theorem davenport_well_defined : DavenportWellDefined

def DavenportWellDefined : Prop :=
  ∀ (p : ℕ) (K : Type) [AddCommGroup K] [Finite K], p.Prime → IsPGroup p (Multiplicative K) →
    (∃ (s : ℕ) (q : Fin s → ℕ), Nonempty (K ≃+ ((i : Fin s) → ZMod (q i)))) ∧
    ∀ (s : ℕ) (q : Fin s → ℕ), (K ≃+ ((i : Fin s) → ZMod (q i))) → davenport K = ∑ i, (q i - 1)
```

### `AdditiveBases.criterion_by_subgroups`

`lean/AdditiveBases/Conjecture.lean:96` · `lean/AdditiveBases/Statements.lean:81–84` · `axioms.log:345`

```lean
theorem criterion_by_subgroups : CriterionBySubgroups

def CriterionBySubgroups : Prop :=
  ∀ (p : ℕ) (Γ : Type) [AddCommGroup Γ] [Finite Γ], p.Prime → IsPGroup p (Multiplicative Γ) →
    ∀ B : Multiset Γ, (∀ H : AddSubgroup Γ, H ≠ ⊤ → 2 * davenport (Γ ⧸ H) - 1 ≤ outside H B) →
      IsAdditiveBasis B
```

### `AdditiveBases.products_of_linear_forms`

`lean/AdditiveBases/LinearForms.lean:133` · `lean/AdditiveBases/Statements.lean:91–96` · `axioms.log:1033`

```lean
theorem products_of_linear_forms : ProductsOfLinearForms

def ProductsOfLinearForms : Prop :=
  ∀ (F : Type) [Field F] (p k q n : ℕ) [CharP F p], p.Prime → q = p ^ k →
    ∀ B : Multiset (Fin n → F),
      (∀ W : Submodule F (Fin n → F), W ≠ ⊤ → 2 * (q - 1) * codim W - 1 ≤ outside W B) →
      ∃ U ≤ B, U.card = (q - 1) * n ∧
        (U.map linearForm).prod.coeff (allExponents n (q - 1)) ≠ 0
```

### `AdditiveBases.bases_contain_full_product`

`lean/AdditiveBases/LinearForms.lean:141` · `lean/AdditiveBases/Statements.lean:99–103` · `axioms.log:1035`

```lean
theorem bases_contain_full_product : BasesContainFullProduct

def BasesContainFullProduct : Prop :=
  ∀ (F : Type) [Field F] (p k q n : ℕ) [CharP F p], p.Prime → q = p ^ k →
    ∀ b : Fin (2 * (q - 1)) → Basis (Fin n) F (Fin n → F),
      ∃ U ≤ pool b, U.card = (q - 1) * n ∧
        (U.map linearForm).prod.coeff (allExponents n (q - 1)) ≠ 0
```

### `AdditiveBases.small_additive_bases`

`lean/AdditiveBases/Consequences/SmallBases.lean:105` · `lean/AdditiveBases/Statements.lean:108–110` · `axioms.log:628`

```lean
theorem small_additive_bases : SmallAdditiveBases

def SmallAdditiveBases : Prop :=
  ∀ q n : ℕ, IsPrimePow q → ∀ b : Fin (2 * (q - 1)) → Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    ∃ B ≤ pool b, IsAdditiveBasis B ∧ B.card ≤ (q - 1) * n
```

### `AdditiveBases.small_additive_bases_sharp`

`lean/AdditiveBases/Limits.lean:43` · `lean/AdditiveBases/Statements.lean:113–115` · `axioms.log:726`

```lean
theorem small_additive_bases_sharp : SmallAdditiveBasesSharp

def SmallAdditiveBasesSharp : Prop :=
  ∀ q n k : ℕ, 2 ≤ q → ∀ b : Basis (Fin n) (ZMod q) (Fin n → ZMod q),
    ∀ B ≤ pool fun _ : Fin k => b, IsAdditiveBasis B → (q - 1) * n ≤ B.card
```

### `AdditiveBases.nonzero_permanent`

`lean/AdditiveBases/Consequences/Permanents.lean:85` · `lean/AdditiveBases/Statements.lean:119–124` · `axioms.log:579`

```lean
theorem nonzero_permanent : NonzeroPermanent

def NonzeroPermanent : Prop :=
  ∀ (F : Type) [Field F] (p n : ℕ) [CharP F p], p.Prime →
    ∀ M : Fin (2 * (p - 1)) → Matrix (Fin n) (Fin n) F, (∀ k, IsUnit (M k)) →
      let wide : Matrix (Fin n × Fin (p - 1)) (Fin (2 * (p - 1)) × Fin n) F := .of fun (i, _) (k, j) => M k i j
      ∃ columns : Fin n × Fin (p - 1) → Fin (2 * (p - 1)) × Fin n,
        Injective columns ∧ (wide.submatrix id columns).permanent ≠ 0
```

### `AdditiveBases.coefficient_sets`

`lean/AdditiveBases/Consequences/Coefficients.lean:65` · `lean/AdditiveBases/Statements.lean:130–134` · `axioms.log:384`

```lean
theorem coefficient_sets : CoefficientSets

def CoefficientSets : Prop :=
  ∀ (p n k : ℕ) [Fact p.Prime] (v : Fin k → Fin n → ZMod p) (L : Fin k → Finset (ZMod p)), (∀ i, (L i).Nonempty) →
    (∀ W : Submodule (ZMod p) (Fin n → ZMod p), W ≠ ⊤ →
      2 * (p - 1) * codim W - 1 ≤ ∑ i with v i ∉ W, ((L i).card - 1)) →
    ∀ w : Fin n → ZMod p, ∃ c : Fin k → ZMod p, (∀ i, c i ∈ L i) ∧ ∑ i, c i • v i = w
```

### `AdditiveBases.bases_with_coefficient_sets`

`lean/AdditiveBases/Consequences/Coefficients.lean:67` · `lean/AdditiveBases/Statements.lean:137–141` · `axioms.log:386`

```lean
theorem bases_with_coefficient_sets : BasesWithCoefficientSets

def BasesWithCoefficientSets : Prop :=
  ∀ p n k s : ℕ, p.Prime → 2 * (p - 1) ≤ k * (s - 1) →
    ∀ (b : Fin k → Basis (Fin n) (ZMod p) (Fin n → ZMod p)) (L : Fin k → Fin n → Finset (ZMod p)),
      (∀ i j, s ≤ (L i j).card) →
      ∀ w : Fin n → ZMod p, ∃ c : Fin k → Fin n → ZMod p, (∀ i j, c i j ∈ L i j) ∧ ∑ i, ∑ j, c i j • b i j = w
```

### `AdditiveBases.three_bases_nowhere_zero`

`lean/AdditiveBases/Consequences/Coefficients.lean:83` · `lean/AdditiveBases/Statements.lean:144–146` · `axioms.log:388`

```lean
theorem three_bases_nowhere_zero : ThreeBasesNowhereZero

def ThreeBasesNowhereZero : Prop :=
  ∀ p n : ℕ, p.Prime → 5 ≤ p → ∀ b : Fin 3 → Basis (Fin n) (ZMod p) (Fin n → ZMod p),
    ∀ w : Fin n → ZMod p, ∃ c : Fin 3 → Fin n → ZMod p, (∀ i j, c i j ≠ 0) ∧ ∑ i, ∑ j, c i j • b i j = w
```

### `AdditiveBases.zero_sum_cycles`

`lean/AdditiveBases/Consequences/Cycles.lean:119` · `lean/AdditiveBases/Statements.lean:150–151` · `axioms.log:428`

```lean
theorem zero_sum_cycles : ZeroSumCycles

def ZeroSumCycles : Prop :=
  ∀ p n N : ℕ, p.Prime → 1 ≤ n → 10 * p * n ≤ N → ∀ w : Fin N → Fin N → Fin n → ZMod p, HasZeroSumCycle w
```

## Appendix B. Lean output for the five numbered intermediate results

These are the full `#check` results, including the implicit section parameters, followed by the corresponding `#print axioms` results.

**`AdditiveBases.choose_levels`** · `axioms.log:702–705`

```text
AdditiveBases.choose_levels.{u_1} {E : Type u_1} [DecidableEq.{u_1 + 1} E] [Fintype.{u_1} E]
  {I : Finset.{u_1} E → Finset.{u_1} E → Prop} (hI : AdditiveBases.IsIndependence.{u_1} I) :
  ∃ lev t, AdditiveBases.AtRest.{u_1} I lev t
'AdditiveBases.choose_levels' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

**`AdditiveBases.olson`** · `axioms.log:278–282`

```text
AdditiveBases.olson.{u_3} {p : ℕ} {K : Type u_3} [AddCommGroup.{u_3} K] [Fact (Nat.Prime p)] [Finite.{u_3 + 1} K]
  (hK : IsPGroup.{u_3} p (Multiplicative.{u_3} K)) (B : Multiset.{u_3} K)
  (long : LT.lt.{0} (AdditiveBases.davenport.{u_3} K) (Multiset.card.{u_3} B)) :
  Eq.{u_3 + 1} (Multiset.prod.{u_3} (Multiset.map.{u_3, u_3} (AdditiveBases.factor.{u_3} p) B)) 0
'AdditiveBases.olson' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

**`AdditiveBases.mul_ne_zero_of_supported`** · `axioms.log:289–295`

```text
AdditiveBases.mul_ne_zero_of_supported.{u_3, u_4} {p : ℕ} {K : Type u_3} {Δ : Type u_4} [AddCommGroup.{u_3} K]
  [AddCommGroup.{u_4} Δ] [Fact (Nat.Prime p)] [Finite.{u_3 + 1} K] (hK : IsPGroup.{u_3} p (Multiplicative.{u_3} K))
  (φ : AddMonoidHom.{u_3, u_4} K Δ) {f f' : AdditiveBases.GroupRing.{u_3} p K} (nonzero : Ne.{u_3 + 1} f 0)
  (supported : ∀ (x : K), Ne.{u_4 + 1} (φ x) 0 → Eq.{1} ((AddMonoidAlgebra.coeff.{0, u_3} f) x) 0)
  (image : Ne.{u_4 + 1} ((AddMonoidAlgebra.mapDomainRingHom.{0, u_3, u_4} (ZMod p) φ) f') 0) :
  Ne.{u_3 + 1} (HMul.hMul.{u_3, u_3, u_3} f f') 0
'AdditiveBases.mul_ne_zero_of_supported' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

**`AdditiveBases.three_parts`** · `axioms.log:334–343`

```text
AdditiveBases.three_parts.{u_1, u_2} {p : ℕ} {E : Type u_1} {Γ : Type u_2} [AddCommGroup.{u_2} Γ]
  [DecidableEq.{u_1 + 1} E] [Fintype.{u_1} E] [Fact (Nat.Prime p)] [Finite.{u_2 + 1} Γ]
  (hΓ : IsPGroup.{u_2} p (Multiplicative.{u_2} Γ)) (v : E → Γ) :
  ∃ S,
    Eq.{u_2 + 1} (AdditiveBases.subsetSums.{u_1, u_2} v S) ↑(AdditiveBases.generated.{u_1, u_2} v S) ∧
      ∃ R R',
        Disjoint.{u_1} R R' ∧
          Eq.{u_1 + 1} (Union.union.{u_1} R R') (compl.{u_1} S) ∧
            AdditiveBases.NonzeroProduct.{u_1, u_2} p v S R ∧ AdditiveBases.NonzeroProduct.{u_1, u_2} p v S R'
'AdditiveBases.three_parts' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```

**`AdditiveBases.subproductsSpan_of_full_length`** · `axioms.log:970–980`

```text
AdditiveBases.subproductsSpan_of_full_length.{u_1, u_2} {E : Type u_1} {F : Type u_2} [Field.{u_2} F] {n : ℕ}
  {v : E → Fin n → F} {A : Set.{u_2} (Fin n → F)} {T : Finset.{u_1} E} {p k : ℕ} [hp : Fact (Nat.Prime p)]
  [CharP.{u_2} F p]
  (nonzero : AdditiveBases.formProduct.{u_1, 0, u_2} v T ∉ AdditiveBases.relations.{u_2} (HPow.hPow.{0, 0, 0} p k) A)
  (full :
    LE.le.{0}
      (HMul.hMul.{0, 0, 0} (HSub.hSub.{0, 0, 0} (HPow.hPow.{0, 0, 0} p k) 1)
        (AdditiveBases.codim.{u_2, u_2} (Submodule.span.{u_2, u_2} F A)))
      (Finset.card.{u_1} T)) :
  AdditiveBases.SubproductsSpan.{u_1, u_2} (HPow.hPow.{0, 0, 0} p k) v A T
'AdditiveBases.subproductsSpan_of_full_length' depends on axioms: [propext, Classical.choice.{u}, Quot.sound.{u}]
```
