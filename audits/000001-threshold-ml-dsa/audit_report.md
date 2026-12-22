# Lean 4 claim-vs-proven audit · Threshold ML-DSA

**Verdict — partial independent verification, with a reproducibility finding.** Lean accepted all 30 listed Digest entries and all 47 entries of the erasure and findings models. I also rebuilt the underlying FIPS 204 correctness proof and checked six of its exported declarations in isolation. The stored full-check record does **not** match this checkout under the repository's own record checker. I cannot certify the entire release from that record. This discrepancy does not demonstrate a false theorem.

**Source root** is `<repo>/notes/000001-threshold-ml-dsa`. All source paths below are relative to it, including `../../tools`. The audited revision is `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Audit files are under `<audit_root>/megaswarm/000001-threshold-ml-dsa/results/`. The source note's own `results/check-full.txt` is a separate file. [Validation](validate.log) confirms that every Lean file retained its initial SHA-256 digest and Git reported no tracked changes in the note.

The [claim register](claims.md) covers the major claims in both requested documents. [Headline signatures](headline_signatures.md) contains 118 source-level entries, including all 93 distinct theorem references in the two tables at `lean/README.md:266–334`. [All entries](index.tsv) and [multiline declarations](declarations.jsonl) give the full inventory, including repeated machine builds.

## 1. Reproducibility finding

**The historical PASS cannot be attributed to these inputs using the supplied checker.** The source record at `results/check-full.txt:1–2,323` names digest `79dec42b1f900b2b` and ends in `PASS`. I recomputed the digest using the recorded path list and the repository function. The result was `783c6291328c6871` over 105,408 selected inputs on Python 3.12.13. Python 3.13.5 gave the same digest and exit status. See [fingerprint.log](fingerprint.log) and [fingerprint13.log](fingerprint13.log) lines 1–5 and 41–43. [fingerprint.py](fingerprint.py) caps the worker pool at three and uses the unmodified digest and comparison functions. The following command was run from the source root with temporary files redirected to the audit directory.

```text
$ python3 -B -X cpu_count=3 ../../tools/check/record.py check check-full
results/check-full.txt was made from other files (…)
COUNT 36 records
exit 1
```

The full path list is in [record.log](record.log) line 37. Lines 2–36 report 35 other records holding. The checker normalizes selected source text, excludes certain files, hashes the resulting list and compares the first 16 hex digits. See `../../tools/check/record.py:65–85,88–107,126–141,197–212`. This is an input check. It cannot identify a changed file or establish when or why the discrepancy arose.

Two checks support treating the stored result as historical evidence only.

* `results/check-full.txt:101–110` reports 23,508 locked statements, 81,749 replayed modules and an additional-kernel pass. The present `lean/claims.lock:1–23513` has 23,513 rows. A lock includes extra basis theorems. The five-row difference alone cannot identify missing exports.
* The current coverage list includes the additional paths in `check.sh:18–29`, including note 000002. The stored list on line 2 lacks that note. `SOUNDNESS.md:72` explicitly excludes current Channels, Consensus and ties above them from the other kernels' coverage. Lines 123–127 explain reuse and multi-host checks. I found no explicit warning there about this specific fingerprint mismatch. The difference between coverage lists by itself does not explain a hash mismatch on the old list.

**Recommended evidence for a release-wide verdict.** Regenerate the record against this revision using the documented environments and retain the per-part lock and replay outputs. A present-day record needs to pass the named `check-full` comparison. The ordinary record stage can omit a check record from its failure conditions unless named, as shown in `../../tools/check/record.py:197–212`.

## 2. What I checked locally

| Scope | Result | Direct evidence |
|---|---|---|
| All 89,618 Lean files, 13,703,566 lines | Read and hashed every file. Scanned for trust-related syntax and traced local imports from listed modules. | [File inventory](files.tsv), [tokens](tokens.tsv), [reachability](reach.tsv), [summary](validate.log) |
| Published names | 25,443 listed occurrences resolved to 24,701 distinct declaration locations. All listed keys have lock rows. | [Catalog](catalog.log), [cross-checks](annex.log) |
| Erasure and findings models | 14 and 17 original source modules built in separate Lake projects. All 47 listed names passed `#check` and `#print axioms`. | [Replay](replay.log) lines 15–98, 99–345, 346–412 and 413–462 |
| Main Lean subset | 72 modules, then six Digest witness modules. Of these 78 original modules, 54 belong to this note and 24 to note 000014. All matched the source bytes. | [Build](build.log) lines 1–11, 224–225 and 354–358, [verification](verify.log) lines 1–113 |
| FIPS 204 | Compiled `Fips204.Proof.Claims` and re-elaborated six original wrapper lines. The broader `Fips204.Main` import closure was not built. | [Scope test](CorrectnessScope.lean), [output](scope.log), [copy checks](annex.log) |

The 23,484 names in `lean/claims.txt` match the top-level lists generated from `TOPS.txt` and the names in `lean/run/index/claims.tsv:1–23484`. There are 14,448 claim rows by name and 9,036 witness entries. The 2,955 tie entries are included. The separate `machine/claims.txt:8–858` lists 1,142 claim and 817 witness occurrences, including 88 bridge entries across four builds. Roles follow the manifests. A witness can be a negative control. Counts do not measure independent security guarantees.

The [45 additional lock entries](additional-locks.tsv) all name theorems mentioned in the respective `basis.txt` files. The extra-theorem mechanism is visible in `../../tools/lean/note.py:417,460` and `../../tools/lean/check.py:196–205,229–230`. I checked key membership and source locations, without recomputing the transitive statement hashes.

### Kernel results

The 77 listed results in the three rebuilt groups used subsets of `propext`, `Classical.choice` and `Quot.sound`. Two findings results used no axioms. No checked name reported `sorryAx`. The six additional wrappers also used only subsets of those three. See [annex.log](annex.log) and [scope.log](scope.log). Selected actual output follows.

```text
$ lake build Check
Build completed successfully (16 jobs).
$ lake build Check
Build completed successfully (19 jobs).
$ python3 -u build.py
Built 72 failed [] blocked []
$ lean -DautoImplicit=false Checks.lean
Digest.Main.decoding : Digest.Decoding
'Digest.Main.decoding' depends on axioms: [propext, Classical.choice, Quot.sound]
'Digest.Main.hides' depends on axioms: [propext, Classical.choice, Quot.sound]
'Digest.Main.packing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The first `lake build Digest` in an isolated project failed during dependency resolution with `Could not resolve host: github.com` ([replay.log](replay.log) lines 1–9). I used the installed Lean 4.34.1 and a read-only local package cache after checking all nine Git revisions against `lean/lake-manifest.json`. The Mathlib pin is `d13f23b723b8a846827a245b89c10fc7d3f11612`. This trusts the cached objects. [build.py](build.py) invokes Lean directly on copied sources with the project options. [verify.py](verify.py) adds the witness files and [checks](build/local/Checks.lean). [replay.sh](replay.sh) records the separate Lake setups. The original scripts target Linux and multiple processor features (`REQUIREMENTS.md:3,27`, `SOUNDNESS.md:121–125`). This run was on macOS arm64. I did not run the release-wide build, secondary kernels, Rust translation, binary validation or benchmark campaign.

## 3. What the locally checked proofs establish

### Correctness when a signature is returned

`lean/Fips204/Main.lean:31–37` exports lengths, monotonicity, transform, round trips, canonicality, ranges and correctness. I checked all of these except the transform wrapper. `lean/Fips204/Proof/Claims.lean:22–53` proves the following proposition from `lean/Fips204/Statement/Claims.lean:95–101`.

```lean
theorem correct : Correct := Fips204.correct

def Correct : Prop := ∀ p, Stock p → ∀ X b pk sk,
  (∀ xi, keyGen p X b xi = some (pk, sk) → pk.length = p.pkLen ∧ sk.length = p.skLen ∧ Paired p X b pk sk) ∧
  (sk.length = p.skLen → Paired p X b pk sk → ∀ M rnd ctx oid s,
    (signMu p X b sk M rnd = some s → verifyMu p X b pk M s = some true) ∧
    (signInternal p X b sk M rnd = some s → verifyInternal p X b pk M s = some true) ∧
    (sign p X b sk M ctx rnd = some (some s) → verify p X b pk s M ctx = some (some true)) ∧
    (hashSign p X b sk ctx oid M rnd = some (some s) → hashVerify p X b pk s ctx oid M = some (some true)))
```

`Stock` selects the three parameter sets at `lean/Fips204/Statement/Claims.lean:12–13`. The signing and verifying functions share a bound. The conclusion requires successful production of the signature. It establishes no minimum success probability.

**Executable scope test.** I proved the conjunction below for the actual definitions and ran the loop with a callback that always succeeds. At zero tries the callback is never used. See `lean/Fips204/Statement/Algorithms.lean:64–68,274–287` and [scope.log](scope.log) lines 7–11.

```text
Fips204.both :
  Correct ∧ ∀ (p : Params) (X : Xof) (b : Bound) (sk mu rnd : Bytes), b.tries = 0 → signMu p X b sk mu rnd = none
none
some 1
```

This rules out inferring availability from correctness alone. The zero-try example is explicitly disclosed at `lean/Fips204/Statement/Claims.lean:91–94` and the rate exclusion at `lean/Fips204/Main.lean:24–27`. The zero bound is below `Bound.least`. The example is not a counterexample to the stated theorem.

### Digest

`lean/Digest/Main.lean:18–37` contains 19 claim exports. All 11 witness entries also checked. The following definitions give three representative types exactly (`lean/Digest/Statement.lean:93–95,183–186,265–267`).

```lean
theorem decoding : Decoding := Digest.decoding
theorem hides : Hiding := Digest.hides
theorem packing : Packing := Digest.packing

def Decoding : Prop :=
  ∀ {ι : Type} [DecidableEq ι] (M : ι → KeyMatrix) (s : Finset ι) (j : ι) (K : Trapdoor) (D : Value)
    (X : ι → Digits), IsTrapdoor M s j K → Opens M s D X → decode K (∑ i ∈ s, M i) D = X j

def Hiding : Prop :=
  ∀ {A : Type} [Fintype A] [DecidableEq A] (D : (A → KeyMatrix) → PMF Bool),
    |chance ((world A).bind fun w => D w.2) - chance ((PMF.uniformOfFintype (A → KeyMatrix)).bind D)| ≤
      mlweAdv (mix₀ D) + mlweAdv (mix₁ D)

def Packing : Prop :=
  ∀ (H : Xof) (b : Bound) (pk M' sig : Bytes), verifyInternal ml65 H b pk M' sig = some true →
    ∃ X, pack H b sig = some X ∧ InRange X ∧ unpack H b pk M' X = sig
```

`Digest.Witness.full` supplies simultaneous trapdoor and opening premises at 4,096 indices (`lean/Digest/Witness/Decode.lean:37–41`, [verify.log](verify.log) line 55). The hiding inequality concerns finite address tables and two advantages for the digest's own instance. Its rank, sampling and caller duties are specified in `lean/Digest/Statement.lean:15–21`. The theorem leaves the advantages symbolic.

### Two machine models and a shorter proof

`machine/models/erasure/lean/LcMain.lean:5–17` proves `Lc.captured_le_f`. Here is Lean's elaborated type from [replay.log](replay.log) lines 103–106.

```lean
Lc.captured_le_f {H D K R : Type} [DecidableEq H] [DecidableEq D] [DecidableEq K] [DecidableEq R]
  {S : Lc.Setting H D K R} {o : Lc.Opts} (W : S.WF) (P : o.Primary) {s : Lc.St H D K R} (h : Lc.Reach S o s) (c : D)
  (hfit : S.fit c = true) (L : List H) (hn : L.Nodup) (hm : ∀ (x : H), x ∈ L → x ∈ S.mem c)
  (hc : ∀ (x : H), x ∈ L → s.cap x c = true) : L.length ≤ S.f c
```

`machine/models/findings/lean/Main.lean:182–187` proves a conditional identification invariant. Lean printed the following type at [replay.log](replay.log) lines 414–416.

```lean
Moulin.Ident.no_false_blame {N : Nat} {P : Moulin.Ident.Params} {wd : Moulin.Ident.World N}
  (hf : Moulin.Ident.card wd.C ≤ P.f) {s : Moulin.Ident.State N} {n : Nat} (h : Moulin.Ident.Run P wd s n) :
  Moulin.Ident.Sub s.Id wd.C ∧ ∀ (p : Moulin.Ident.Pair N), p ∈ s.Disp → Moulin.Ident.meets wd.C p = true
```

The `Run.finding` constructor requires `Sound`. Incoming accusations and pairs must already satisfy the conditions in `machine/models/findings/lean/Model.lean:191–205`. The proof preserves these properties through the identification rules. The source explicitly separates the reliability of the underlying checks. Neither of these two model builds establishes a theorem about particular processor instructions.

**Verified simplification.** In [Simplified.lean](Simplified.lean) I preserved the imports, variables, predicate and statement of the helper `Lc.whole_or_higher` at `machine/models/erasure/lean/LcMain.lean:39–58`. The eight-line proof body becomes one line, `grind [whole, allNew, Inv.c1, Inv.e2, Inv.c4]`. It imports `LcReach`, so it does not use the original lemma. [Lean's output](simplified.log) reports only the three standard axioms.

## 4. What the other statements say

These are readings of the actual signatures and predicate definitions. The independently checked subset is in sections 2–3. The [appendix](headline_signatures.md) supplies multiline statements and locations.

### Games and the meaning of a win

* `lean/Common/Prog.lean:4–20,37–46` defines an inductive computation with arbitrary PMFs and dependent calls. The draws range over a Lean type without a global `Fintype` premise. A call budget restricts marked calls on every path. It leaves local computation and branching costs unpriced. The binary bridge separately requires finite rational draws (`machine/bridge/README.md:27–32`).
* `lean/Common/Oracle.lean:5–25` distinguishes lazy sampling with a table from a fixed function. Read the actual environment of each reduction. For example, the Gyre engine uses `World.plain H E`, while the code game has separate idealized labels.
* `lean/Common/Threshold.lean:198–218,234–270` requires a born and protected key. Agreed moves can affect protection even if a new holding never completes. `Model.unapproved`, `Model.unanswered` and `Model.unreleased` use different predicates. Approval can excuse a message before any partial signature is released. Lines 273–298 define additional goals. A bound for one goal does not establish all the others.

### Representative threshold results

| Source declaration | Where the assumptions enter |
|---|---|
| `Rime.unforgeable : Claim` at `lean/Rime/Main.lean:31–37` | `lean/Rime/Statement.lean:253` conjoins seven properties. Lines 77–101 require honesty, corruption coverage, dealer selection, sound identity signatures, injective fixed-length encodings and compatible counts. The identity refusal parameter is external. Lines 140–142,178–182 add caps for the numerical claim. The exact classical and quantum statements at 214–225 have distinct call premises. |
| `MoulinMajority.unforgeable : Unforgeable` at `lean/MoulinMajority/Main.lean:8` | Lines 54–68 of `lean/MoulinMajority/Statement.lean` specify the setup, sizes, calls, moves, loss and the key-only endpoint with full public vector. Lines 69–84 give separate one-key, stock, lattice and quantum forms. The approval and sealed-layer limitations appear in `README.md:195` and `lean/TIES.md:780–782`. |
| `Gyre.Engine.Main.unforgeable : Unforgeable` at `lean/Gyre/Engine/Main.lean:17` | `lean/Gyre/Engine/Statement/Game.lean:289–293` requires `p.Ok`, `Bounded 𝒜 qG a` and `6 ≤ L`. The conclusion retains terms for stock signing with additional information, masks, matrix regularity and engine error. The typical-matrix interpretation concerns the size of the term. |
| `Nilas.atRows : AtRows` at `lean/Nilas/Main.lean:32` | `lean/Nilas/Statement/Rows.lean:31–39` restricts the row, counts, total calls and offers. The classical caps include 2^128 calls and 2^40 offers. The adaptive setting and all-but-one corruption condition appear in `lean/README.md:300`. |
| `MoulinTables.Main.onEngine : Run.UnforgeableOnEngine` at `lean/MoulinTables/Main.lean:119` | Frazil's predicate in `lean/MoulinTables/Statement/Engine/Translator.lean:200–206` assumes `Joined X k ε`, `N ≤ 2 ^ 65` and `MailCalls`. The core and joined models do not establish every Rust step. `lean/TIES.md:23–26` labels the respective entries “no”. |
| `Graupel.from_lwe_and_lattices : FromLweAndLattices` at `lean/Graupel/Main.lean:33` | `lean/Graupel/Statement/Corollaries.lean:49–53,83` specializes `UnforgeableWith`. It still requires `T ≤ N`, `N ≤ 128`, `#C < T`, nonnegative error, evaluator correctness and bounded activity. The assumption on the evaluated circuit matters independently of the endpoint substitution. |

For example, the exported Moulin name expands first to the following exact predicate. This shows why a proof of the Lean proposition still requires separate evidence for the magnitudes of its terms.

```lean
def Classical (G : Setup) (A : Adversary G Win) (n M : ℕ) : Prop :=
  G.Ok ∧ Clean.Sizes G M ∧ n ≤ 2 ^ 258 ∧ (∀ i, Law.Calls Move.isOra (A i) n) ∧ Sends Move.isOra A M
def Unforgeable : Prop := ∀ G A n M, Classical G A n M →
  forgery G A ≤ loss G (fun κ => World.rom.nma65 true (forger G κ A) + fixedPoint n M) + collision n M
```

### Two mathematical claims in the README

**Local tests.** `LowerBounds.Reject.Gauss.attemptsMldsa65 : AttemptsMldsa65` at `lean/LowerBounds/Reject/Gauss/Main.lean:17` establishes a statement about the honest pass probability in the specified proof model. `lean/LowerBounds/Reject/Gauss/Statement.lean:251–259` reads as follows.

```lean
def Mldsa65 (M : Model T 11 256 D) : Prop :=
  M.TestOk ∧ M.PiecesOk ∧ M.width = width65 ∧ (∀ d, ∃ c, IsChallenge c ∧ M.chal d = negacyclic c) ∧ HardKeys M
def AttemptsMldsa65 : Prop :=
  ∀ D : Type, (∀ M : Model 9 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 66) ∧
    (∀ M : Model 13 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 1500) ∧
    (∀ M : Model 17 11 256 D, Mldsa65 M → M.KeyFree (1 / 2 ^ 64) → M.passHonest ≤ 1 / 60000)
```

The simulation quantifiers appear at lines 129–135. The geometric criterion and its heuristic interpretation appear at 222–236. The companion `attemptsLocal` uses `M.Local` and `M.KeyFreeChecked` at 262–265. `README.md:51–55` correctly qualifies the result. A probability ceiling is not a deterministic minimum number of trials in each successful run.

**Communication.** `LowerBounds.Bytes.Spectral.Main.mldsa65 : Mldsa65` at `lean/LowerBounds/Bytes/Spectral/Main.lean:6` bounds the cardinality upper limit Ω on output sets under a simulation-error premise. `lean/LowerBounds/Bytes/Spectral/Statement.lean:70–82` specifies the stock condition and rate cases. The longest transcript interpretation and conditioning on the combiner's view matter. `ideas/walls/signer-bytes.md:63–70` explicitly leaves application to a full real game open. The 1,084 and 1,085 byte figures use different rounding conventions documented at `proofs/lower-bounds/signer-bytes.md:13–19,79`. I found no contradiction there.

### From standards to code and binaries

* **Verifier agreement.** `Fips204.Main.agrees : Agrees` at `lean/Fips204/Main.lean:42` requires `b.ball ≤ 256`, a 1,952-byte key, successful expansion and a returned challenge. Its equivalence includes the 3,309-byte signature length and 55-hint verifier (`lean/Fips204/Statement/Model.lean:24–31`). This is a different statement from the conditional signing correctness rechecked above.
* **Translated Rust.** `Refine.Mldsa.refines : Claim` at `lean/ties/Refine/Mldsa/Main.lean:6` covers eight properties in `lean/ties/Refine/Mldsa/Statement.lean:7–11,127`. It uses the crate's bounds. `Rime.Tie.refines` at `lean/ties/Refine/Rime/Main.lean:25` includes a `Form.bound = false` implication (`lean/ties/Refine/Rime/Statement.lean:18–19`). `Refine.Gyre.Main.unforgeable` at `lean/ties/Refine/Gyre/Main.lean:32` requires `Words64`, at most 128 holders, stock and answer laws and game premises (`lean/ties/Refine/Gyre/Statement/Bound.lean:13–17`). `Refine.Nilas.secureAtRows` at `lean/ties/Refine/Nilas/Main.lean:33` requires a setting, calls, `Y.Ok`, `Nilas.Bounded` and separate classical and quantum budgets (`lean/ties/Refine/Nilas/Statement/GameRows.lean:31–40`).
* **Binary theorem.** In quorum-65, `Threshold.Moulin.secure : Secure JCode.entry reduction` at `machine/shared/all/lean/Moulin/End.lean:10` concerns program text. `Threshold.Moulin.On.secure` at `machine/quorum-65/lean/MoulinBinary/End.lean:43` concerns the binary pair. Compare `machine/quorum-65/lean/Moulin/Stmt.lean:31–39` with `machine/quorum-65/lean/MoulinBinary/Stmt.lean:18–31`. Both require fit committees, `Spread γ`, query and command limits and five budgets. The binary predicate also requires `A.Budget (off B code) 0`. The 2^59 limit counts commands in this statement.
* **Bridge.** `Bridge.Check.binary` at `machine/bridge/all/Bridge/CheckBinaries.lean:15–16` instantiates `BinaryBound`. Lines 17–33 of `machine/bridge/all/Bridge/Bounds.lean` require rationality, no barred steps and budgets, with goals `unexcused` and `atHome`. The ideal board, fixed committees, no clones and limitations on honest runs and extensions are explicit at `machine/bridge/README.md:25–36`.
* **Sponge.** `Threshold.Sponge.Five.indifferentiable` at `machine/shared/quorum/lean/Sponge/FiveGames.lean:6–14` has parameter `L : Nat`. The statement imposes `Start`, pathwise `Paid`, and `Upto L`, and bounds simulator queries by four (`machine/shared/quorum/lean/Sponge/FiveStmt.lean:15–21,38–54`). `machine/shared/quorum/lean/Sponge/FiveDef.lean:11–13` distinguishes ordinary short SHAKE128 inputs from a special tagged encoding. The ideal random permutation is a modeling choice.

## 5. Assumptions and disclosure

The note clearly separates proof, test, paper argument, assumption and trust at `SOUNDNESS.md:11–18`. These categories materially affect the interpretation of the headline table.

| Disclosure | What must still be supplied |
|---|---|
| A1, line 53 | Hardness of each endpoint. The estimators in `README.md:138–144` are external. No security-bit claim follows from the kernel alone. |
| A2, line 54 | Random-oracle behavior and separation where needed. Quantum results also need the circuit and query-accounting steps described in `lean/README.md:53–61`. |
| A3, line 55 | Exact distributions, ideal channels or arithmetic when not derived. Typed inputs, dealer behavior and omitted network work are described in `lean/README.md:85–90`. |
| A4, lines 56 and 91–95 | Bounded loops or streams and any extensions beyond them. Exceptions include Whiteout, dealt wrap and Nilas under a root key. Some results extend only the final verifier. See `lean/BOUNDS.md:3–15,19–29`. |
| A5, line 57 | Feasibility of reductions beyond counted queries. The presence of a budget alone does not bound running time. |
| A6, line 58 | Laws for calls left abstract by ties. `lean/LAWS.md:45–53` reports 1,845 clauses, including 759 idealized and one open. The open `Graupel.Luck.Passing` concerns a circuit pass rate, explicitly discussed at line 70. Lines 9–11 describe limits of the inventory. |
| A7, line 59 | Approval rules, fresh randomness, non-rollback state, counters, erasure and other caller obligations. The note does not claim that all are enforced. |
| A8, lines 60 and 101 | Processor behavior, modeled leakage and caller rules. See `machine/README.md:11–22,99–108` for timing and the treatment of non-returning calls. |
| T1–T2, lines 66–67 and 72–74 | Kernel, compiled libraries, scripts, premise tests and sample provenance. Secondary kernel coverage is explicitly incomplete for current modules. |
| T3, lines 68 and 76–87 | Fidelity of games, specifications and transcriptions. The cross-note VCVio relationships have separate limitations and were not independently replayed. |
| T4, line 69 | Charon, Aeneas and its port, outside crates, library models and the Rust compiler. `lean/BOUNDS.md:7` adds unchecked indexing, formatter, scalar bounds, word size and fixed-point details. |
| T5, line 70 | Processor and call models, correspondence of binary files and theorem bytes, and the surrounding caller. Compiler trust differs for the validated binaries and ordinary Rust builds. |

The tie table at `lean/TIES.md:7–90` independently counts to **14 full, 19 partial and 41 without transfer of the model bound**. These are entries for particular forms. “No” can still include a useful functional refinement. See also the return assumptions at `lean/TIES.md:128–136`.

**Non-vacuity.** `SOUNDNESS.md:105–107` acknowledges incomplete witnesses and controls. `lean/README.md:33–42` identifies games lacking a proved successful honest run and warns that chosen tables, toy KEMs and always-signing identity schemes have limited scope. An example of a satisfied predicate does not establish that every operational instantiation satisfies it. Conversely, a missing witness does not prove an inconsistent hypothesis. I did not establish an undisclosed vacuous security theorem.

## 6. Trust-sensitive syntax and limits of inspection

[scan.py](scan.py) scanned all 61,399 files under `lean/` outside ties, 20,750 under ties, 7,467 under `machine/` and two under `code/tools/`. [reach.py](reach.py) followed ordinary local import lines from the entry modules for each part. It reached 89,013 unique files, and every declared location was in the corresponding local closure. This is a source approximation. External imports, generated code, parser extensions and compiled dependencies require object-level verification.

| Source evidence | Interpretation |
|---|---|
| `lean/check/controls/sorry/Control/Main.lean:2`, `lean/check/controls/twin-proof/Control/Early.lean:2`, `lean/check/controls/native-decide/Control/Main.lean:2`, `lean/check/controls/new-axiom/Control/Main.lean:2` | Both literal `sorry` hits, the one `native_decide` and one added axiom are checker fixtures. No `bv_decide` hit. `lean/README.md:111` describes the controls. |
| `lean/check/controls/hidden-sorry/Control/Main.lean:2–4`, `lean/check/controls/twin-modules/Control/Twin.lean:2`, `lean/run/Mutants.lean:44–45,73–74` | Includes genuine test uses of `admit` and tooling references to `sorryAx`. Most `admit` token hits are identifiers, e.g. the function at `lean/Block/Joined/Statement/Joined.lean:131`. |
| `lean/ties/test/fast/Fast.lean:1–4` | `Aeneas.Fast.trust {p : Prop} : p` is an unrestricted axiom. The faster test copy intentionally omits proofs (`lean/ties/test/fast/run.py:4–11,115–121`). No local path from a listed module to this file was found. It cannot justify treating test results as kernel proofs. |
| `lean/Common/Seal.lean:7–9` | The only reached `opaque` token is a subtype with an equality fixing its value. Both `Seal.identity` and `Seal.wrap_eq` report no axioms ([replay.log](replay.log) lines 12–14). The other two opaque hits are at `lean/ties/test/KemCall.lean:10` and `lean/ties/test/recompile/Replay/Prim.lean:31`. |
| `lean/ties/Rust/ChainLocked/Funs/PrepareWire.lean:473,488`, `machine/shared/all/lean/Lang/Logic.lean:1–8` | Of 70 reached `partial` tokens, 42 in ties were not followed by `def`. The other 28 were machine `partial def` declarations, including metaprogramming. Module reachability alone says nothing conclusive about an individual proof term's dependence on such code. |
| [tokens.tsv](tokens.tsv), [reach.log](reach.log) | 1,455 lexical `#print axioms` sites overall and 1,443 reached. Expected messages such as `machine/quorum-65/lean/Moulin/Check.lean:21–24` are source assertions. The independent outputs are in the local logs. |

**Scope of the conclusion.** The whole-tree scan and source-level signature extraction are automated. [catalog.py](catalog.py) resolves declarations by namespace, matches the note's proposition index and records earlier scope lines. Machine definition matches are labeled candidates. Exact source declarations can contain named predicates, section variables, implicit arguments and nested conditions. Only the rebuilt subset has fresh elaborated types and axiom evidence here. I did not manually prove every predicate satisfiable, validate the paper-only claims, assess cryptographic hardness or search for attacks on the protections. The demonstrated discrepancy concerns release evidence. No undisclosed proof failure or cryptographic counterexample is established by this audit.


## 7. Rechecking the two audit examples

Run these commands in the audit output directory after the local builds. Both examples use Lean 4.34.1. The saved library path points to this machine’s read-only package cache and audit objects.

```sh
LEAN_PATH="$(cat libpath.txt)" LEAN_NUM_THREADS=2 lean -DautoImplicit=false CorrectnessScope.lean
LEAN_PATH="$PWD/build/erasure/.lake/build/lib/lean" lean Simplified.lean
```

The [signature index](index.tsv) is tab-delimited. Its first three columns select the development, build part and role. Search the fourth column by full Lean name. For the original line breaks, read the same entry in [declarations.jsonl](declarations.jsonl). The `context_lines` field identifies earlier scope commands and the `manifest_line` and `lock_line` fields point into the selected development.
