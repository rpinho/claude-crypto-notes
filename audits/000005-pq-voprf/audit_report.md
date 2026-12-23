# Sylvanite · Lean 4 claim versus proof audit

**22 of 22 source statements match. The full build remains unverified.** The implementation files contain proof terms for all 22 claims. The 22 statement placeholders live in a separate import tree. I verified a subset with Lean 4.34.1, including concrete sampler checks and the suite parameters. None of C1–C22 was independently typechecked end to end here.

**One reproducibility finding matters for the verdict.** The repository’s own checker rejects both published Lean run records when asked to validate them by name. All 4,866 selected inputs match the checked-out Git commit. I cannot attribute the mismatch to a specific file or infer a theorem failure from it. I found no verified contradiction in a headline proposition and no demonstrated impossible premise making an entire claim vacuous.

| Item | Audit scope |
|---|---|
| Source root `S` | `<repo>/notes/000005-pq-voprf` |
| Commit | `a9d52cd52f439085d5bcb306a8c318cd258878e9` |
| Output root | `<audit_root>/megaswarm_wave2_applied/000005-pq-voprf/results/` |
| Reading convention | File references resolve from `S`, including the **source** directory `results/`. `Spec/`, `Proof/`, `Gen/`, `TCB/` and `Witness/` below abbreviate subdirectories of `S/lean/Sylvanite/`. Artifact links resolve beside this report. All line numbers are one-based. |
| Coverage | `README.md:1–194`, `SOUNDNESS.md:1–699`, `lean/README.md:1–52`. Whole-tree lexical and import analysis covered 4,036 Lean files and 601,655 lines. I reviewed the headline declarations and selected definitions, proofs, witnesses, and checking code in detail. This was not a manual review of every proof step. |

## 1. Findings and evidence

### F1 · The stored success records do not validate against this checkout

`results/check-one.txt:1–5` and `results/check-full.txt:1–5` both record `6bcccd7837deb8ab`. The recorded full run reports builds, several kernel checks, replay of 3,994 modules, a full comparison of 22 claims and 347,763 declarations with zero refused (`results/check-full.txt:7–39,54–68,154–155,247`). These are historical reports. The corresponding one-claim record covers only C1 (`results/check-one.txt:7–18`, `SOUNDNESS.md:668`).

I ran the shared checker in the source working directory with bytecode writing disabled and temporary storage under the audit output. The following are selected output lines. The long parenthesized lists of inputs are in the complete logs.

```text
$ python3.13 -B ../../tools/check/record.py check check-one check-full
results/check-full.txt was made from other files (…)
results/check-one.txt was made from other files (…)
COUNT 20 records
exit=1

$ python3.13 -B provenance.py
recorded check-one and check-full 6bcccd7837deb8ab verdicts PASS PASS
recomputed 77f79fbaa9689f9d match False
files 4866 lean 4051
independent aggregation 77f79fbaa9689f9d
```

- The same named check failed using Python 3.15.2 and 3.13.5. The latter matches the version in the stored runs. The 4,051 Lean inputs include the note’s 4,036 and 15 outside it. The record spans shared tools and a sibling standards note. The digest excludes most documentation and results and normalizes some comments and whitespace (`../../tools/check/record.py:66–110,126–141`). I separately aggregated the checker’s per-file digests and compared tracked inputs with Git blobs, treating the two symbolic links as links. No tracked input differed. This verifies the current snapshot alone.
- `check.sh:100–112` checks agreement of module and export identifiers within the joined full record and checks for three stages. Its calls to `records` name other tests. `../../tools/check/lib.sh:100–104` passes those names to `record.py`. At `../../tools/check/record.py:197–212`, a mismatch for a record of kind `check` is fatal only if its stem is explicitly named. With the names in `check.sh:111–112` the Python checker printed both mismatches and returned `True`. This reproduces that component only. I make no claim that all of `check.sh quick` passed.
- This exception is documented in `../../tools/check/README.md:47–53`. `SOUNDNESS.md:663–684` describes how records and locks work. The local mismatch is a limit on corroboration, with no established cause. To close it, regenerate the pinned full record for this snapshot and explicitly validate it by name before using it as build evidence.

[Named check on Python 3.13.5](records13.log) · [Other interpreter](records.log) · [Digest and default names](provenance.log) · [Selected inputs](record-inputs.tsv) · [Git comparison](tree.log)

### What Lean checked locally

The installed compiler matches `lean/lean-toolchain:1` and `tools/pins.toml:4–6`. A byte-for-byte copy of `lean/` under `build/lean/` isolated the build. `lean/lakefile.toml:6–15` requires generated local Aeneas and standards packages plus Mathlib at `d13f23b723b8a846827a245b89c10fc7d3f11612`. Those local packages were absent. The failure below occurred during dependency acquisition, before claim elaboration. The note’s complete Linux pipeline also calls for x86-64 with AVX-512 (`README.md:194`, `SOUNDNESS.md:663`).

```text
$ uname -sm
Darwin arm64
$ lean --version
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
$ lake --version
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ lake build Solution
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
exit=1
$ lake env lean Solution.lean
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
exit=1
$ lean --run …/tools/Axioms.lean [17 module names from offline.txt]
axioms: 442 declarations checked, 0 refused
exit=0
```

**Verified subset.** The 17 modules whose local imports close over the Lean distribution alone passed separate compilation with the project’s implicit-variable options, replay by `leanchecker` and the note’s axiom checker. The checker skips Meta declarations in its final declaration pass (`tools/Axioms.lean:213–218`). The count of 442 refers to declarations that the checker counted. The replay tool uses the installed Lean kernel.

- `Proof/Math/Sample/TableCheck.lean:21–41` contains kernel decisions for lengths 96 and 255, sorted tables, the total-weight and tail inequalities, and the mass inequality over 256 indices. `decide +kernel` here uses kernel evaluation. These statements concern the integer formulas at lines 7–19 and 26–31. Their use in the complete sampling proof has additional dependencies.
- [SuiteCheck.lean](SuiteCheck.lean) proves the four values of `(verifiable, e, simBits, K)` by cases and reflexivity, exhibits an eligible suite, and checks three expansions of `num`. The proof uses the actual imported parameter declarations (`Spec/SuiteId.lean:6–12,25–30`, `Spec/Par.lean:5–9`, `Spec/ParSuites.lean:4–18`). `#print axioms` reported no axioms for these three audit theorems or the six sampled table theorems in that file. It reported `[propext, Quot.sound]` for `Sylvanite.Fips202.getD_flatMap`.
- The 22 `#print axioms` commands in [PrintClaims.lean](PrintClaims.lean) failed at `import Solution` because `Solution.olean` was unavailable. They produced **no per-claim axiom lists**. The helper `tools/comparator/Match.lean` initially lacked `Lake.Check.Axioms` when compiled directly. I staged the Lean 4.35.0 checker sources as described at `tools/kernels.sh:22–30` and successfully built `Match:olean` with 4.34.1. Running the comparison still requires both compiled project trees.

[Lake output](build.log) · [Offline modules](offline.txt) · [Compiler and print results](offline.log) · [Replay](replay_verbose.log) · [Axiom checker](axioms.log) · [Comparator build](comparator.log)

### Source-level proof integrity

`lean/Challenge.lean:1–14` and `lean/Solution.lean:1–13` each import twelve modules. `lean/claims.txt:1–9` pairs the trees, while `lean/lakefile.toml:27–33` gives them separate targets. All 22 declaration texts from `theorem` through the end of the type match exactly, including hypothesis order, nested quantifiers and inline comments. Each implemented theorem has a body. Every name appears in `lean/claims.lock:285–306`. Matching source text and finding lock entries cannot establish equality of elaborated constants or validate the lock hashes. The comparator checks the elaborated terms, prohibited imports and allowed axioms (`tools/comparator/Match.lean:83–100`).

| Search | Verified source result |
|---|---|
| Solution imports | 3,664 local modules including the root. The 1,272 modules shared with the Challenge closure contain common dependencies. Zero Challenge modules are in the Solution closure. This is import reachability, which can exceed the dependencies of an individual proof. |
| `sorry`, `sorryAx`, `admit` | 22 standalone `sorry` bodies under `lean/Challenge/`, one per claim. The other code occurrence of `sorry` is the syntax constructor in `tools/mutate/Check.lean:25`. Tools reference `sorryAx` for checking at `tools/comparator/Match.lean:27`, `tools/References.lean:35` and `tools/mutate-spec/Elab.lean:16`. All 31 `admit` hits in Sylvanite refer to `desk.admit` or `serve.admit`, defined at `Gen/Tokens/Desk.lean:712` and `Gen/Tokens/Serve.lean:133`. |
| `axiom`, `opaque`, `unsafe`, `native_decide` | No active explicit declarations of new axioms or opaque constants, no `unsafe` and no `native_decide` in the Solution closure. The two active `opaque` tokens outside it are reducibility hints at `tools/Raw.lean:132,181`. The tools contain 21 `unsafe` tokens and a co-simulation substitution at `tools/cosim/fast/Aeneas.lean:238–244`. |
| `partial` | 159 occurrences in `lean/Meta/`, 15 in `lean/Second/`, 30 in `tools/`, four in `writeup/Export.lean`. Zero in `lean/Sylvanite/`. The Solution import closure includes the Meta commands. In particular `lean/Meta/Num.lean:12–37` computes numerals during elaboration. |
| `#print axioms` | The two pre-existing commands are self-tests at `tools/selftest/Early.lean:60–61`. The note instead traverses dependencies in `tools/Axioms.lean:13–22,62,213–238`, permitting `propext`, `Classical.choice` and `Quot.sound`. |

`README.md:124` describes proofs free of placeholders. `SOUNDNESS.md:12,32,39` explicitly distinguishes the proof dependencies from the unproved templates. That narrower reading is supported by the scan. The custom scanners use lexical rules, so generated declarations and external library dependencies require compiled checking.

The public helper declarations in `lean/Sylvanite/Solution/Hardening.lean:26–30` are `Sylvanite.Claim.PwId.eq_row (s : PwId) : ∃ t : SuiteId, t.tagged ∧ s.row = t.row` and `Sylvanite.Claim.follows (s : SuiteId) : s.row.Follows`. The other two extra theorem declarations found there and in the other Solution modules are private helpers `onLists` at `lean/Sylvanite/Solution/Time.lean:36–47` and `types` at `lean/Sylvanite/Solution/Tokens.lean:16–19`. The 22 headline names also match `lean/pins.lock:1–22` in order. The C15 declaration has local `open Suites in` at `lean/Sylvanite/Solution/Time.lean:49`.

[All files and SHA-256 values](files.tsv) · [Every marker with line and context](markers.tsv) · [Declaration index](declarations.tsv) · [Scan totals](scan.log) · [Statement pairs](claims.tsv)

### Two more checks and a proof simplification

[RingCheck.lean](RingCheck.lean) reuses `Spec/Lemmas/Math/Primes/Ring.lean:5–21` and extracts `Spec/Math/Primes/Cat3.lean:2–8,10–17` with `ℕ` denoting `Nat`. I omitted the Mathlib import chain and `p_prime` at line 9. The output below checks the parameter identity and both Boolean ring tests only. The tests check the vector lengths, a product, evaluation, the power relation and a divisibility condition. Primality and the mathematical consequences of the checks still require the omitted development.

```text
$ lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false RingCheck.lean
'PrimeCert.Cat3.l_mul_g' does not depend on any axioms
'PrimeCert.Cat3.ring256' does not depend on any axioms
'PrimeCert.Cat3.ring64' does not depend on any axioms
'Sylvanite.Sample.mass_check' depends on axioms: [propext]
exit=0
```

[ShortProof.lean](ShortProof.lean) shortens `Sylvanite.Fips202.length_flatMap_const` (`Spec/Lemmas/Math/Fips202/Lists.lean:35–39`) to `induction l <;> simp_all [Nat.mul_succ, Nat.add_comm]`. It preserves every binder. Both proofs print `[propext, Quot.sound]` ([output](short.log)). This is a small simplification. I found no verified dramatic shortcut for a headline proof. For example, C6 is already one projection at `lean/Sylvanite/Solution/Rom.lean:59`. Its substance is in `Proof/Headline.lean:11–15` and the underlying proofs of refinement and security.

## 2. What the 22 formal statements say

The status for each row is **proof body present, signature matched, full kernel check pending**. Each name below has prefix `Sylvanite.Claim.`. The appendix includes every exact type, the two source locations, the disclosure row, and the recorded fully qualified rendering with inferred arguments. A bundled predicate can contain conditions beyond the visible outer binders.

| ID and theorem | Property and limits of the proposition |
|---|---|
| C1 `fips` | The shipped sponge and Keccak implement a hash layer for `shakeBlock`. Byte inputs converted least-significant bit first agree with the 1,088-bit output of the referenced FIPS 202 definition. `Spec/Code/Hashing.lean:14–36` limits squeezing to 136 bytes. See `Proof/Impl/HashInst.lean:11–12` and `Proof/Math/Hash.lean:19–22`. |
| C2 `correct` | All four suites, all compatible hash instances. Includes loaded contexts, verified core, API, Plain scheme, bridge and password contracts, return and refinement results, equal real games, trace refinement under loads, constants and bounds table, and typed-oracle one-attempt and session bounds. Constructor validity and host obligations matter (`lean/Sylvanite/Solution/Code.lean:98–145`, `Spec/Code/Final/Claims.lean:25–39`). |
| C3 `ct` | The listed source traces are simulatable given public views and permitted disclosures. Contains separate marking assertions for quiet and shipped hash layers. `Spec/Claims/Calls.lean:18–31` enumerates groups. `Spec/Claims/Call.lean:10–23` conditions the tape equality on a specified tape and a successful return. |
| C4 `fault` | Response behavior for the specified single changes, checksum and replay or cutoff under a modeled latch, and a bound summing over halt points. `Spec/Code/FaultDefs.lean:60–85` requires valid server state and the checking flag for the relevant cases. See `Spec/Fault.lean:52–68`. |
| C5 `live` | Fixed-hash agreement conditional on successful generation and blinding and the direct-evaluation premise. Separately bounds run failures, blind failures, and selected game failures in ROM and QROM. ROM budgets include `q + 2^42 ≤ T` and `q + 2^40 ≤ T` respectively (`lean/Sylvanite/Solution/Live.lean:42–60`). Exclusions at `SOUNDNESS.md:468`. |
| C6 `omu` | Classical one-more forgery under an uncorrupted key and one tag. Requires `AtServers`, positive key budget, zero value, session and close counts, and `n.work ≤ T`. Bounds the probability by the reduction expression and proves `Uses`. |
| C7 `prf` | Classical all-calls forgery, POPRF simulation, simulator hash cost and password guessing. Adds `6 * n.hash` to required work. One victim with password mass bound, plus separate costs for server and client sessions. |
| C8 `priv` | Consistency, verification, naming and load laws for every hash on the specification. ROM client simulation with deviations, equal-length left/right and POPRIV1 bounds, key soundness and traced target-client forms. Left/right advantage is bounded by twice the client term. |
| C9 `ver` | Requires a verifiable suite. Includes wrong output, nonuniqueness, exact simulation, POPRIV2, batches, both unlinking bounds and target forms. The unlinking distribution has one length per head. The rejection count is global in the ordinary game. |
| C10 `qomu` | QROM restricted and all-calls one-more inequalities, explicit programs and use bounds. Quantifies over register, choices, ordered encodings and embedding. The two branches have different work conditions, including `n.key = u + 1` and `n.work + 2^11 * n.session ≤ T` for the second. |
| C11 `qprf` | QROM distance and guessing bounds including a separate one-key form. Existential tags precede the adversary. `Aims`, positive count ceilings, work and the zero `Pw.wLoose` count qualify the comparisons (`Spec/Final/QClaimsAim.lean:8–29`, `Spec/Final/QClaimsSearch.lean:14–23`). |
| C12 `qpriv` | QROM counterparts of the specification laws, request privacy, simulation and key soundness. Verification and unlinking require the verifiable flag. Uses `qsessions`, `qmade` and `qtries` (`Spec/Final/QClaims.lean:18–31,76–91`). |
| C13 `traced` | Source trace refinement and ROM/QROM game bounds with larger counts, a leakage dictionary and loaded context. Includes conditional verification and unlinking. Key derivation, shortening, erasure, corruption delivery, checksum and dispatch are excluded as stated in `SOUNDNESS.md:469`. |
| C14 `perm` | First-block equality at Keccak-f and classical sponge indifferentiability with slack `N²/2^512`. Transfers selected bounds to a random permutation. Requires bounded inputs and `2^15 ≤ l` for the plain API or `2^17 ≤ l` with traces. Counts include the honest-party allowance. |
| C15 `time` | Bounded steps for specific classical reduction programs and drivers, two rate schedules, restricted permutation block parameter, quantum list operations and trace overhead. The permutation branch requires `2^15 ≤ d.val` and `136 * d.val < 2^30`. `SOUNDNESS.md:241,400,471` limits requests and distinguishes these programs from C6/C7. |
| C16 `ind` | Client composition and exchange rule over simulated clients, with trace, permutation and quantum versions. `Tied` is a substantive premise under every fixed hash and every bounded observer. The exchange loss doubles the observation loss (`Spec/Ind/Claims.lean:65–90`). |
| C17 `client` | Library holder compared to the modeled ideal client. Covers a constrained exchange of one new object. `Hides` requires matching code, limit ≤ 1,024, burst ≤ limit and positive period, with extra conditions on output revelation and both worlds (`Spec/Ind/ShippedClaims.lean:54–85`). |
| C18 `tok` | Token forgery and panic bound, collision reduction for repeated acceptance, privacy and ordering, honest visit bound, origin admission, key list selection and publisher rules, and client invariants. `IsType` guards suite-specific conclusions. `OnceAlways` quantifies over a fixed-hash model and bounds repeated acceptance by a finder’s success (`Spec/Tokens/Keccak.lean:10–16`). |
| C19 `desk` | Ideal desk comparison and exchange, finite `Mem` apart from open objects, list soundness, state properties, at most 17 coin requests per step and return guarantees over Plain. Requires consistent feeds, skew 3,600, period at least 86,400 and a common window. The separate carried-file result needs `Feed.Lawful` (`Spec/Tokens/DeskClaims.lean:37–43,62–70,90–100`). |
| C20 `harden` | Classical, tagged suites only. Covers online and offline guessing, forgery, data keys, verdicts, quota, game correspondence and a specific honest sequence. The open-channel cases require verifiability. The capped cases require an honest window. The `2^-66` term concerns `Carries` with valid costs, initial state, lengths and resource premises (`Spec/Claims/Hardening.lean:16–21,53–64`). |
| C21 `hidden` | ROM and QROM service privacy, account simulation and exchange, probing and refilled quota, uniform handles, limited denial and binding, game correspondence. The service-only game excludes records and web-server calls. The simulation receives inputs and specified leakage (`SOUNDNESS.md:524–536,578–586`). |
| C22 `uc` | Classical ROM functionality, authenticated, single-input arbitrary-response and verifiable branches, plus amended JKX18 Fig. 3 with single input, one key, tag and length and restrictions on free queries. Includes `Uc.Untouched`, call preservation and honest-failure costs. See `Spec/Uc/DataSealed.lean:19–22` and `SOUNDNESS.md:462–464`. No general composition or complete OPAQUE security theorem is asserted. |

### The main inequalities and what the games enforce

`Spec/Claims/Rom.lean:11–31` resolves the abbreviated binders `twice : Bool` and `h : ∀ O, Hashing O` and identifies the API game, simulator, reduction and numerical terms. `Spec/Code/Final/Claims.lean:21–23` uses a mean over hash functions. Its lines 33–39 separately identify fixed-hash games with the specification. This distinction explains why C1 and C2 do not discharge the oracle assumption.

`Spec/Final/Claims.lean:23–52,88–107` gives the counts and bounds. Writing `q` for sessions, `u` for keys, and `A(C)` for the definition `assumed C`, the plain ROM terms are

```text
work = hash + 2^43 (key + upkeep) + 2^12 (eval + load) + 2^5 (value + check)
            + 2^40 (session + start) + 2^9 (close + finish) + 2^10
ε_cl(q,T) = q / 2^b + 4 T / 2^202 + T² / 2^440
ε_srv(C,u,T) = u [ K (A(C) + T / 2^202) + T² / 2^442 + 1 / 2^200 ]
```

`A(C)` is the sum of two explicit Module-LWE advantages with weights `m` and `(P.e + 1) m` and a PRF advantage. `P.e` here is a protocol parameter distinct from the bound’s verification exponent. `Uses` includes a PRF query ceiling of `(2 * nMain + nChk) * e + v + 1`, with request count `e` and last count `v`. C6 uses `n.check` for `v`. C7 uses `n.hash`. These formulas leave the computational advantages as quantities. Lean does not posit they are small by adding global axioms.

| Suite | Tagged | Verifiable | `b` | `e` | `K` |
|---|---|---|---:|---:|---:|
| P192T | yes | no | 97 | 0 | 15 |
| V192 | no | yes | 95 | 39 | 3 |
| V192T | yes | yes | 95 | 39 | 3 |
| B192 | no | yes | 93 | 42 | 3 |

`Spec/Claims/Suite.lean:27–40` supplies the row and changes `(K,b)` to `(K+1,b−1)` for traces and `(K,b−5)` for quantum traces. The full quantum expressions have additional terms (`Spec/Final/QClaims.lean:18–41`).

- **Counting outputs.** `Spec/Final/Server.lean:54–70,83–97,165–183` tracks previously seen and given values. The winning list has exactly `cnt * nOut + 1` entries with distinct inputs, no given input, an uncorrupted key and successful checks. This is a game about counts per key and tag. `Spec/Final/Password.lean:31–33,71–85` places the mass of every set of at most `g+1` passwords, equal lengths and exposure restrictions inside the winning event. An out-of-scope distribution cannot establish a useful password guarantee.
- **Client privacy.** `Spec/Final/Client.lean:55–85,101–116,161–179,198–220` checks the short-key reference, maintains a shared rejection count, enforces equal-length challenges, masks outputs in the verdict game and defines the wrong-output event. The simulator starts with lengths. It may use the actual input for output construction after the verdict. Exact simulation forces the identity deviation. The full-versus-short law in `Spec/Final/Loads.lean:7–11` concerns successful loads of the corresponding shortened key.
- **The advertised verification number.** `README.md:7,73–75,87` uses `2^-39` for V192/V192T and `2^-42` for B192. C9 gives an **upper bound** of `R/2^e + ε_cl(n.start,T)` for the wrong-output event when `n.work + 2^14 * n.finish + R ≤ T`. The two-world bounds can have twice the client term. The quantum rejection term is `R * (513/512) / 2^e`. The README number describes the check-slot contribution. It is not an equality for every incorrect reply or the entire failure bound. `SOUNDNESS.md:69–75,112,115,458` supplies these qualifications. This is a disclosed scope distinction.
- **Potential vacuity.** C8 ends in `CrowdT … False`. At `Spec/Traced/Final/CrowdDefs.lean:14–32` the predicate is a conjunction of privacy and an implication from the verification flag. `False.elim` discharges only the optional verification implication (`lean/Sylvanite/Solution/Rom.lean:108–111`). C9 supplies the conditional verification branch at lines 147–152. The other privacy conclusions remain substantive. For unlinking, `m = 0` gives a trivial reciprocal bound in extended nonnegative reals. The theorem also quantifies over positive `m`. This edge case does not empty the game.
- **Existence checks.** `Spec/Code/HashInst.lean:22–34,45–85` constructs the shipped and oracle instances. `Witness/ClientClaims.lean:33–54` obtains a loaded context from C2 and instantiates C8/C9. `Witness/Budgets.lean:28–65` and `Witness/Quantum/Premises.lean:17–27,56–57` exhibit counts, choices and embeddings. `Witness/Answered.lean:74–90` uses C5 to get an answer for some oracle. This is weaker than a fixed SHAKE256 run. `SOUNDNESS.md:598–607` explicitly notes that several witnesses demonstrate counts alone. Such witness proofs were inspected as source here.
- **Bound becoming uninformative.** A right side ≥ 1 can be true without providing a useful probability guarantee. The document’s password convention is twice the baseline `p_G`. `SOUNDNESS.md:132–157,161–214,216–256` separately labels the cost substitutions, mixed calls, other keys, own work and elapsed-time effects. The numerical boundaries in the tables generally come from a script. Named specializations include `tok_year` and `desk_year` (`Witness/Tokens/Year.lean:10,37–75`), each requiring a claim and additional conditions.

## 3. Assumptions, disclosures and trusted code

**Disclosure assessment.** The note identifies its main assumptions in `SOUNDNESS.md:280–313` and the trusted components in lines 315–402. The principal conditions below are explicit there or in the claim headers. I found no verified undisclosed mathematical assumption in the reviewed paths. This conclusion is limited by the unavailable full build and the volume of definitions. In particular, a proof from the three standard logical axioms can quantify over an idealized game or leave a computational advantage on its right-hand side.

| ID | Disclosed premise and effect | `SOUNDNESS.md` |
|---|---|---|
| A1 | A single 136-byte SHAKE256 block is idealized as a random function, with superposition access for the QROM. Correct evaluation of SHAKE256 does not establish this idealization. | 14, 271, 286 |
| A2 | Decisional Module-LWE for the parameters and reductions in the theorem, including the quantum setting where used. The theorem retains the relevant advantage. | 264, 287 |
| A3 | Power-residue PRF security for classical queries even when the algorithm is quantum. The relevant query count depends on the game and can include hash calls. | 288, 299 |
| A4 | Secret, independent uniform coins, seeds and masters. The games supply draws. Real entropy sources are trusted. | 289, 374 |
| A5 | Key validation and references, proper generation, seed and label discipline, single-use state including copies, a single proof per attempt, aggregate stopping and retirement. The games do not enforce lifetime. No global rejection or request counter exists in the API. | 290, 411, 458 |
| A6 | A classical uniform permutation replaces the oracle idealization in the permutation games. The quantum transfer is outside the Lean claim. | 291, 460 |
| A7 | Efficiency of the classical computations where step bounds are absent. Simulated client outputs and certain choice-based decoding in C22 receive explicit exceptions. | 292, 471 |
| A8 | Quantum advice, memory, list operations and efficiency, including extra assumptions behind tree estimates. The claims bound specified operations. They do not certify physical resource costs. | 140, 245, 293, 400, 460 |
| A9 | SHA-256 collision resistance and an efficient collision finder for applying the repeated-token result. No random-oracle premise for that component. | 14, 294 |
| A10 | Genuine consistent lists and stable expiry, compatible clocks and settings, secret intact wallets, failure counters, MAC key policy and one durable single-writer spent-token store per scope. Client offsets ≤ 3,000 seconds and the combined lead < 82,500 are among the assumptions. | 295, 301–307, 493–507 |
| A11 | One victim, constrained password distribution, fixed or idealized Argon2id with no modeled leakage, a persistent decoy secret, authentic references and P192T channel, reliable records and counters. The implementation’s Argon2id leakage is explicitly acknowledged. | 296, 378–380, 426, 511–536 |
| A12 | Atomic calls and durable secret storage without rollback, monotone clocks, independent refill scheduling, uniform key access and body-only anonymous transport. Real overlapping calls, deadlines and offline behavior differ. | 297, 309–313, 477, 536 |

### Modeling details that affect interpretation

- **Probability and state.** `Spec/Oracle.lean:12–29,49–79,94–119` uses probability mass functions, inductive oracle programs and pathwise cost predicates. `Spec/Final/Model.lean:14–32,69–89` allows a state type with an initial distribution. The ROM keeps a lazy query log. It is inaccurate to describe all classical state as finite. `Spec/Quantum.lean:3–43` gives each register a finite basis and finite superposition input set, with arbitrary choices of these data, a normalized initial vector, instruments and constrained query permutations. The game interfaces remain classical. C19’s finite-state assertion covers `Mem` beside open objects (`lean/Sylvanite/Solution/Tokens.lean:71–76`).
- **Public information and corruption.** The game exposes reference, tag and lengths. It allows adaptive server-key corruption, excludes adaptive client and master corruption, and constrains labels and advice. The token lists are taken as genuine and unsigned. There is no blanket ideal-signature premise (`SOUNDNESS.md:408–414,503`).
- **Leakage and exchange.** `SOUNDNESS.md:475–507,538–586` identifies what is given to simulators. C16’s simulator can be computationally unbounded. C17 leaks object linkage, limit status and periods. C19 permits settings, offsets, counts, refusals, parts of store state and calls. C21’s actor receives inputs in the clear and a view of account history and comparisons. Equality of leakage and restrictions on subsequent actions are substantive. The host as shipped is expressly excluded from the C21 exchange claim at line 536.
- **Particular application promises.** `README.md:149–160` depends on more than the OPRF. C18 separates issuance forgery from double spending. Key holders can issue tokens and the latter property depends on the ledger. The cited token-year values assume particular counts, configurations and a dated list policy (`SOUNDNESS.md:255`). C20 distinguishes online guessing from theft of an exposed key, charges later answers and restricts when service impersonation is covered. `SOUNDNESS.md:511–520` also identifies exclusions for theft of pending state and the scope of capped bounds. C21 allows persistent handles. The name-hiding result has timing, record, history, quota and key-currentness conditions (`SOUNDNESS.md:524–536`).

### What has to be trusted even after a successful build

| Item | Trust boundary and evidence | `SOUNDNESS.md` |
|---|---|---|
| T1 | Lean kernel and elaborator, libraries, definitions, tools, source meaning, and trusted commands `Instrument`, `Simulate`, `Calls` and `Num`. The checker comparisons have stated exceptions. The VCVio comparisons cover selected semantics. | 319–340 |
| T2 | rustc, Charon, Aeneas and its port, rewriting and extraction, hand-supplied classes and library semantics. Allocation succeeds and dropping is effect-free. The second translation shares front end, types and models. | 342–353 |
| T3 | Primitives, barriers and compiler hints. `TCB/Ct/Holds.lean:5` names `Sylvanite.ct_models_hold` under a target instance. | 355–359 |
| T4 | Compilers, runtime dispatch, CPU and WebAssembly engine. Native and browser evidence consists of checks and tests. | 361–370 |
| T5 | Untranslated entropy, storage, scheduler, clocks, locks, latch, host dispatch, external crates and wrappers. Narrow contracts have partial supporting results. The full games are not restated for every real host. | 372–382 |
| T6 | Generated trace semantics, public values, merged operations, primitive and caller timing assumptions. Seven of thirteen processors reportedly showed small timing differences outside the model. See also `README.md:124`. | 384–396, 418–436 |
| T7 | Unit-cost pointer machine and driver, adversary-reported steps and quantum operation interpretation. | 398–402 |

**Iteration limits.** `SOUNDNESS.md:325–332` discusses the 20-step honest token visit, the timed drivers’ limits, trace construction budgets, the finite sampler fallback, coin loop and specification retries. The visit cap counts exhaustion as failure. The driver bound is supported by a stability theorem. The actual capped sampler is part of the reduction. The desk coin loop has a separate round bound. Relevant source locations are `Witness/Tokens/VisitLonger.lean:11`, `Witness/Bounds.lean:241`, `lean/Sylvanite/Solution/Tokens.lean:82–85` and `Witness/TokDesk/Ends.lean:9`. The claim about the modeled latch excludes several fault types listed in `SOUNDNESS.md:438–454`. No general availability, physical timing, erasure or fault resistance follows.

## 4. Remaining README claims and their status

This inventory supplements C1–C22. It records the note’s assertions without independently assessing cryptanalytic costs or constructing attacks.

| README lines | Claim and level of support |
|---|---|
| 5–25 | Two-message published-key interface with no trusted setup or per-client protocol state. The shifted symbol is multiplicative, blinding is independent for nonzero shifted input, and input hashing includes the key. The field has a 662-bit prime and a subgroup of roughly 213 bits. These are design and arithmetic claims. The discussion of quantum versus classical access is a qualification on the PRF assumption. |
| 27–39, 73 | Prime-norm plaintext ring, evaluation quotient, short representatives bounded by 5 for the small polynomial, 31-bit modulus there, and a packed degree-64 construction with a 48-bit modulus. `Spec/Math/Primes/Cat3.lean:6–16` contains `p_prime`, `l_mul_g` and both ring certificates. Locally verified items are listed above. The representative bound and reproducible search narrative were not independently rederived. |
| 41–53 | Client noise, coset sampling, bounded secret embedding and validation support statistical privacy. The text reports a 9–14-fold improvement in one bound, 93–97 per-session bits plus query terms, additive loss, and limits once a key and output are available. C2, C8 and C12 cover formal versions. The explanatory smoothing intuition alone does not establish them. |
| 55–67 | Exact decryption on the proved domain, extraction without rewinding, typed oracle proofs, classical PRF calls, reduction factors and masked projections. The note describes the hash-based key and request proofs, codeword commitments, masked sumcheck and the projection error parameter. C2, C6–C13 and the supporting lemmas give the formal scope. The separate weakened-specification example named in the README is at `Witness/ServerSuites.lean:40`. |
| 69–83 | Hidden checks are client-verifiable only. Repeated and dummy slots, output hash and check budget underpin the verifiable cases. Tags select a linear combination of two keys with a consistency check and hash conditions. The daily default and larger-message estimate are implementation and sizing statements. |
| 85–108 | Four suites including the 31-output batch and unverified tagged variant. V192’s 62.5 kB exchange and 415 kB public key are reported means. The 30.1 ms and 4.01 ms figures are benchmark medians. Relative communication and performance comparisons are empirical, outside the security theorems. |
| 110–124 | The four code claims and eighteen game, refinement or application claims refer to translated Rust. The note also claims control cases for weakened specifications and premise witnesses. `SOUNDNESS.md:590–607` separates affected models, while lines 609–657 distinguish mutation and host tests. None of those controls constitutes a counterexample to a proved headline. |
| 126–143 | The note gives PRF and lattice cost estimates and comparisons with ML-KEM, limits key use and restricts its category-3 estimate to malformed-key acceptance and one narrow forgery case. It flags QROM square-root losses and estimated exhaustion of the bounds within a key lifetime. These are conditional projections and stated limitations. Threshold support, key updates and private metadata are absent. Composition inside OPAQUE needs a further argument. |
| 145–160 | Privacy Pass issuance, spending, prefetch and client exchange, including the conditional ROM 1/64 example, and password-hardening claims about guesses, service privacy, account handles and retirement. Their formal content and limitations are in C17–C21 and A9–A12 above. |
| 162–172 | Translation comparison, library-model agreement subject to conditions, co-simulation, trusted generators, classical/quantum oracle model, VCVio comparisons, mathematical lemmas and mutation tests. `references/References/Oracle.lean:27,88,134–175`, `Lwe.lean:11`, `Prf.lean:75` and `Merkle.lean:536,623` in that directory are separate comparisons. `SOUNDNESS.md:339` excludes some semantics and the quantum model. The mutation counts at lines 615–630 include surviving changes. |

**Supporting mathematical theorems.** The exact source excerpts following the claim appendix give the four mathematical results highlighted in `README.md:169` and the shifted smoothing corollary. Smoothing has positivity and quadratic-form conditions, projection requires a certified numerical inequality and a norm premise, the subset count needs injective evaluation points and failure on the full set, and sponge indifferentiability is for a single output block in the stated model. I have not independently recompiled these dependencies.

## 5. Reproduction and scope

[scan.py](scan.py) reads the originals, writes the inventory and checks source signatures against the templates and the `SOUNDNESS.md` table. [offline.py](offline.py) compiles the closed subset in dependency order. [provenance.py](provenance.py) uses the supplied normalized digest algorithm. [verify_tree.py](verify_tree.py) checks Git blobs, the Lean source copy and file hashes. Run these from the output directory in this workspace. The record checks use the original note only for reads.

```sh
python3 -B scan.py
TMPDIR="$PWD" PYTHON_CPU_COUNT=4 python3.13 -B provenance.py
python3 -B verify_tree.py
python3 -B offline.py
R="$PWD"
S="<repo>/notes/000005-pq-voprf"
cd "$R/build/lean"
export LEAN_PATH="$PWD"
modules=$(sed 's/\.lean$//;s|/|.|g' "$R/offline.txt")
printf '%s\n' "$modules" | xargs leanchecker -v
printf '%s\n' "$modules" | xargs lean --run "$S/tools/Axioms.lean"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -Dlinter.all=false "$R/RingCheck.lean"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false "$R/ShortProof.lean"
```

The offline script includes diagnostic attempts that fail without `Solution.olean` or the separately staged comparator modules. Inspect individual exit lines. [ring.log](ring.log), [short.log](short.log) and [axioms.log](axioms.log) are results of the additional commands. The full pinned build, the lock checks, new translation and execution of the application tests remain outside the successful local checks. I assessed proof scope and functional correctness. I did not develop a cryptographic attack or an executable break of the scheme.

## Appendix A · Exact headline signatures

Types are copied from `lean/Sylvanite/Solution/` through the last token before the proof assignment. Namespace `Sylvanite.Claim` applies to every heading. For QROM, the section variable declaration is included, and Lean adds the variables used by each type. The source note’s [fully qualified renderings](supplied-statements.md) are included separately to show inferred binders and instances. They remain supplied evidence. The A and T annotations per claim reproduce the scope of the disclosure table. `SOUNDNESS.md:93` adds T1 generally, T2 and T3 for source claims, and T4 and T5 when interpreting a compiled program.

### C1 · `Sylvanite.Claim.fips`

`SOUNDNESS.md:99` lists T1-T3. Statement in `lean/Challenge/Hash.lean:8–10`, placeholder on line 11. Implementation in `lean/Sylvanite/Solution/Hash.lean:8–11`, signature through line 10. See `lean/claims.lock:290` and the supplied rendering at `results/statements.md:5–13`.

```lean
theorem fips : (∃ H : Hashing shakeBlock, H.toHasher = @Hasher.sponge_rs Perm.keccak_rs) ∧
    ∀ m, Standards.bitsOfBytesLsb (bytes (List.ofFn (shakeBlock m))) =
      (Standards.Fips202.SHAKE256 (Standards.bitsOfBytesLsb m) 1088).toList
```

### C2 · `Sylvanite.Claim.correct`

`SOUNDNESS.md:100` lists T1-T3, T6, A1 for its last part, for passwords A11. Statement in `lean/Challenge/Code.lean:79–126`, placeholder on line 127. Implementation in `lean/Sylvanite/Solution/Code.lean:98–161`, signature through line 145. See `lean/claims.lock:286` and the supplied rendering at `results/statements.md:15–194`.

```lean
theorem correct (s : SuiteId) : let S := s.row
    (∀ O [Hashing O],
      (∃ cx, S.Loads cx) ∧
      -- the core
      (∃ (h : S.C.Fits) (f : Consts.ProofFits S.cl S.key), Verified S.rust S.C h f) ∧
      -- api.rs
      Api.Common ∧ Api.Verdict S.rust s.column.size ∧
      -- scheme.rs
      (Impl.Scheme.PlainMethods ∧ Impl.Scheme.Naming ∧ Impl.Scheme.Plain) ∧
      -- code/bridge, over any schemes, and over `Plain`
      (∀ {S K St Sk E R : Type} (I : scheme.Scheme S K St Sk E) (J : error.Rand R) (X : Type),
        Bridge.Codec ∧ Bridge.Handles X ∧ Bridge.Fresh I J ∧ Bridge.ClientOps I J X ∧ Bridge.ServerOps I J X ∧
          Bridge.System I J X ∧ (Bridge.SchemeEnds I → Bridge.ModuleEnds I J X)) ∧
      (∀ {R : Type} (J : error.Rand R) (X : Type), Bridge.ModuleEnds Impl.Scheme.plain J X) ∧
      -- code/pw, under contracts for the host
      (∀ {η K St SK α : Type} {I : sylvanite_pw.host.Host η K St SK} (H : Pw.HostSpec I) (p : Pw.Hon K St SK α)
        (x : Pw.Job η α), Pw.HardenCall H p x → H.Runs x p) ∧
      (∀ {η K St SK T : Type} {I : sylvanite_pw.host.Host η K St SK} (H : Pw.HostSpec I) {J : sylvanite_pw.limit.Ledger T}
        (S : Pw.LedgerSpec J) h l p (resp : Pw.Str), Pw.WaitingWf p →
        (∀ secret : Pw.Str, Pw.Small secret.val → Pw.Guards H S (sylvanite_pw.limit.enrolled I J h l p secret resp) h l 0 p
          (Pw.Harden.enrolled (Pw.waitingV p) (Pw.sV secret) (Pw.sV resp)) Pw.bV (·.length ≤ num(333 + digestBytes) + secret.length)) ∧
        ∀ stale, Pw.Guards H S (sylvanite_pw.limit.verified I J h l p stale resp) h l 0 p
          (Pw.Harden.verified (Pw.waitingV p) stale (Pw.sV resp)) Pw.openedV Pw.OpenedWf)) ∧
    -- a model host that calls api.rs with coins from a tape meets the contract; `X` holds what api.rs must meet for it
    (s = .P192T ∨ s = .V192T → ∀ g : Pw.Given, ∃ X : Pw.Setting, X.id = S.rust.id ∧ X.S = S.D.spec ∧
      X.hs = g.hs ∧ X.twice = g.twice ∧ X.hard = g.hard ∧ X.shape = g.shape ∧
      ∀ O, ∃ H : @Pw.HostSpec O (X.hs O) _ _ _ _ (X.host O),
        @Pw.HostSpec.ans O (X.hs O) _ _ _ _ _ H = (X.coins O).ans X.hard ∧
        @Pw.HostSpec.shape O (X.hs O) _ _ _ _ _ H = X.shapes) ∧
    -- games
    (∀ O (h : Hashing O) Good, @Code.ApiRefines O h S.rust.id (Code.spec S.D.W Good S.D.β)) ∧
    Code.Plays S.D S.rust.id ∧ Code.AllOptions S.D S.rust.id ∧
    -- SHAKE256 of sponge.rs
    (∀ twice, (Code.api S.D S.rust.id twice Hashing.shake).play S.D.good (fixed Hash.shakeBlock) =
      (S.D.spec.mapLeak Code.noAttempt).play S.D.good (fixed Hash.shakeBlock)) ∧
    (∀ cx, S.Loads cx → cx.s = S.rust ∧
      -- traces, over an oracle whose calls reveal lengths only; completing the trace of a request's check takes 2 ^ 20 hash calls
      (∀ [Leak.Dict], Code.TracedRefines S.D cx S.lo S.hi (2 ^ 20)) ∧
      -- traces, over the sponge: the code at Keccak-f and over any permutation
      ∀ m, Code.RefinesTraced S.D m cx S.lo S.hi (2 ^ 20) ∧ Code.ShipsTraced S.D cx.s.id m) ∧
    -- constants, and the suite's column of the table of bounds
    s.Same ∧ (S.tagged ↔ S.P.e ≠ 0) ∧ (S.verifiable ↔ S.P.nChk ≠ 0) ∧
    Impl.Numbers.Shape S.rust ∧ Impl.Numbers.PdOk S.rust ∧
    Sylvanite.Numbers.Holds S.C S.cl S.key s.column.privacy s.column.inputs s.column.shown ∧
    ∃ ok : S.cl.Ok, let Z := S.C.full S.cl S.key
      (∃ ε₁ ε₂, ε₁ + ε₂ ≤ 1 / 2 ^ s.column.shown.leanAtt ∧
        Z.ViewHides (ok.sim (H := S.C.hashes)) S.D.Good ε₁ ∧ Z.ShortWhp ε₂) ∧
      Sylvanite.Numbers.Simulated Z (ok.sim (H := S.C.hashes)) S.D.Good s.column.shown.leanSes
```

### C3 · `Sylvanite.Claim.ct`

`SOUNDNESS.md:101` lists T1-T3, T6, for passwords A11. Statement in `lean/Challenge/Code.lean:136–142`, placeholder on line 143. Implementation in `lean/Sylvanite/Solution/Code.lean:170–177`, signature through line 176. See `lean/claims.lock:287` and the supplied rendering at `results/statements.md:196–217`.

```lean
theorem ct : (∀ c ∈ secretCalls, c.ConstantTime) ∧
    ∀ s : SuiteId, let S := s.row; ∃ (h : S.C.Fits) (f : Consts.ProofFits S.cl S.key),
      -- any layer whose traces declassify nothing and nest at most 8 deep
      (∀ O [Hashing O] d, LeakCode.Quiet d → LeakCode.Marked S.rust S.C h f d) ∧
      -- the layer of sponge.rs, also on damaged keys and faults
      letI := Hashing.shake
      LeakCode.Marked S.rust S.C h f Leak.Of.shake.tr ∧ LeakCode.MarkedAll S.rust S.C h f Leak.Of.shake.tr
```

### C4 · `Sylvanite.Claim.fault`

`SOUNDNESS.md:102` lists T1-T3, T5, T6. Statement in `lean/Challenge/Code.lean:153–155`, placeholder on line 156. Implementation in `lean/Sylvanite/Solution/Code.lean:187–191`, signature through line 189. See `lean/claims.lock:289` and the supplied rendering at `results/statements.md:219–226`.

```lean
theorem fault (s : SuiteId) {O : Bytes → Block} [Hashing O] : let S := s.row.rust
    (Api.Tolerates S (Api.sizesN S) ∧ Sum.Joined S) ∧
    (Sum.Sums ∧ Sum.Examples) ∧ Fault.OneNumber ∧ Fault.Replayed ∧ Fault.Price
```

### C5 · `Sylvanite.Claim.live`

`SOUNDNESS.md:108` lists A1, A4, A5, in the ideal world of POPRF also A2, A3, A7, A8, T6. Statement in `lean/Challenge/Live.lean:32–74`, placeholder on line 75. Implementation in `lean/Sylvanite/Solution/Live.lean:42–107`, signature through line 84. See `lean/claims.lock:294` and the supplied rendering at `results/statements.md:228–475`.

```lean
theorem live (s : SuiteId) : let S := s.row
    -- any hash function, the specification with typed hash calls
    (∀ H seed i sk, (S.seeded.keyGen seed).val H = some (some (i, sk)) → ∀ tag inputs rnd req st,
      (S.seeded.blind ⟨sk.kid, sk.full⟩ tag inputs rnd).val H = some (some (req, st)) →
      (∀ j, (S.seeded.lift (S.typed.direct sk tag (inputs j))).val H ≠ some none) →
      (S.seeded.lift (S.typed.checkKey sk.pk sk.π)).val H = some (some ⟨sk.kid, sk.full⟩) ∧
      ∃ resp out, (S.seeded.lift (S.typed.evaluate sk tag req)).val H = some (some resp) ∧
        (S.seeded.lift (S.typed.finalize st resp)).val H = some (some out) ∧
        ∀ j, (S.seeded.lift (S.typed.direct sk tag (inputs j))).val H = some (some (out j))) ∧
    -- random oracle: an honest run
    (∀ twice (h : ∀ O, Hashing O) A q T, (∀ seed pk, (A seed pk).QBound q) → q + 2 ^ 42 ≤ T →
      (mean fun O => ((S.api twice (h O)).honest S.Allowed A).eval O false) ≤ s.runFails q T) ∧
    -- Blind under any key that loads
    (∀ twice (h : ∀ O, Hashing O) A q T, A.QBound q → q + 2 ^ 40 ≤ T →
      (mean fun O => ((S.api twice (h O)).blinds S.Allowed A).eval O false) ≤ s.blindFails q T) ∧
    -- calls in the server games; with traces
    Code.Defined S.D S.rust.id S.plain S.blindBits S.tagBits ∧
    (∀ [Leak.Dict] cx, S.Loads cx → Code.DefinedT S.D cx S.lo S.hi (2 ^ 20) S.traced S.blindBits S.tagBits) ∧
    -- quantum random oracle
    ∀ M : Reg Bytes, let ok := S.Allowed
    (∀ twice (h : ∀ O, Hashing O), let api O := Code.api S.D S.rust.id twice (h O)
      -- correctness
      (∀ (A : _ → _ → (Qrom M).Prog _) (q T : ℕ), (∀ seed key, Asks (A seed key) q) → q + 2 ^ 42 ≤ T →
        mean (fun O => (qfixed O M).run ((api O).honestIn (M := qfixed O M) ok A) false) ≤ 1 / 2 ^ s.q.wrongBits +
          1 / 2 ^ S.blindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ S.tagBits + T / 2 ^ num(digestBits / 2 - 9) + T ^ 3 / 2 ^ num(digestBits - 4)) ∧
      -- liveness
      (∀ (A : (Qrom M).Prog _) (q T : ℕ), Asks A q → q + 2 ^ 41 ≤ T →
        mean (fun O => (qfixed O M).run ((api O).blindsIn (M := qfixed O M) ok A) false) ≤
          1 / 2 ^ S.blindBits + 9 * (q + 2 ^ 11 : ℕ) ^ 2 / 2 ^ S.tagBits + T / 2 ^ num(digestBits / 2 - 9)) ∧
      -- failures in the server games
      S.D.QDefined (S.qgame twice h M) noAttempt S.plain 12 S.blindBits S.tagBits) ∧
    -- failures in the server games, with traces
    (∀ [Leak.Dict] cx, S.Loads cx → QDefinedT S.D cx S.lo S.hi (2 ^ 20) S.qtraced S.blindBits S.tagBits 12 M) ∧
    -- failures in the ideal worlds of the simulators of `qprf` and, with traces, of `traced`
    ∃ tags : TS.Tags s.q.T, ∀ pk p π κ₁ κ₂ κ₃, let U := s.q.thin pk; let G := s.q.T
      U.Refuses G π κ₁ κ₂ (.plain G) S.qspec S.plain id Count.heard id
        (fun A => G.restS (upA G.β.lower askStr (seeing (Srv.relabel noAttempt) A)))
        (U.simulator (M := M) (K := ℕ) G π noAttempt tags p κ₃)
        (fun n => qfailBound S.blindBits S.tagBits n (n.tags S.P.nMain)) ∧
      ∀ [Leak.Dict] cx, S.Loads cx → ∀ m, let c := 2 ^ 20; let E := completeIn cx S.P S.lo S.hi c m
        U.Refuses G π κ₁ κ₂ s.q.makerL (S.D.specL.addLeak E) S.qtraced (·.told c) (Count.heardAt c) (toldFirst E)
          (QPrfL.prfOn S.shows G) (fun u a => (QPrfL.simulatorT (K := ℕ) S.shows G U π tags p κ₃ u a).addLeak E)
          (qfailShown S.blindBits S.tagBits S.P.nMain)
```

### C6 · `Sylvanite.Claim.omu`

`SOUNDNESS.md:109` lists A1-A5, A7. Statement in `lean/Challenge/Rom.lean:47–50`, placeholder on line 51. Implementation in `lean/Sylvanite/Solution/Rom.lean:55–59`, signature through line 58. See `lean/claims.lock:295` and the supplied rendering at `results/statements.md:477–495`.

```lean
theorem omu (s : SuiteId) (twice h) : let S := s.row
    ∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 → n.work ≤ T →
      (S.game twice h).servers (S.spec.omu A) ≤ S.server (S.forger.omu n.key A) n.key T ∧
      S.Uses (S.forger.omu n.key A) T n.eval n.check
```

### C7 · `Sylvanite.Claim.prf`

`SOUNDNESS.md:110` lists A1-A5, A7. Statement in `lean/Challenge/Rom.lean:58–72`, placeholder on line 73. Implementation in `lean/Sylvanite/Solution/Rom.lean:66–82`, signature through line 80. See `lean/claims.lock:297` and the supplied rendering at `results/statements.md:497–544`.

```lean
theorem prf (s : SuiteId) (twice h) : let S := s.row; let Γ := S.game twice h
    -- forgery with all calls
    (∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      Γ.servers (S.spec.omu A) ≤ S.server (S.forger.prf n.key (S.spec.omu A)) n.key T + S.client n.session T ∧
      S.Uses (S.forger.prf n.key (S.spec.omu A)) T n.eval n.hash) ∧
    -- POPRF, and the typed hash calls of its simulator
    (∀ A n T, AtServers A n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      gap (Γ.servers A) (S.spec.ideal S.prfSim A true) ≤
        S.server (S.forger.prf n.key A) n.key T + S.client n.session T ∧
      S.Uses (S.forger.prf n.key A) T n.eval n.hash) ∧
    Headline.Cheap S.D ∧
    -- passwords of one length: any `g + 1` have mass at most `p`, for `g` guesses
    ∀ g p A n T, Within A Pw.srvCalls Pw.cliCalls n → 0 < n.key → n.work + 6 * n.hash ≤ T →
      Γ.pw g p A ≤ p + S.server (S.forger.pw n.key g p A) n.key T + S.client n.session T + S.client n.start T ∧
      S.Uses (S.forger.pw n.key g p A) T n.eval n.hash
```

### C8 · `Sylvanite.Claim.priv`

`SOUNDNESS.md:111` lists A1, A4, A5, for target clients T6. Statement in `lean/Challenge/Rom.lean:82–99`, placeholder on line 100. Implementation in `lean/Sylvanite/Solution/Rom.lean:91–111`, signature through line 108. See `lean/claims.lock:298` and the supplied rendering at `results/statements.md:546–592`.

```lean
theorem priv (s : SuiteId) (twice h) : let S := s.row; let Γ := S.game twice h
    -- laws of the specification for every hash function, which tie the function of a key and the simulated clients to the scheme
    (∀ H, S.spec.Consistent H ∧ S.spec.Verifies H ∧ S.sim.Names H ∧ S.sim.NamesShort H ∧ S.spec.LoadsAlike H) ∧
    -- simulated clients, who stop after `lim` rejected responses
    (∀ lim A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients lim A) ((S.spec.simulated S.sim false).withClients lim A true) ≤ S.client n.start T) ∧
    -- left or right inputs; Finalize reveals its verdict only
    (∀ A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
        (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * S.client n.start T) ∧
    -- POPRIV1
    (∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work ≤ T →
      gap (Γ.servers (Prod.fst <$> wrap (trans false) A ()))
        (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤ 2 * S.client n.session T) ∧
    -- keys
    (∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ S.client 0 T) ∧
    -- target clients among others, with traces at the constants of `traced`
    ∀ [Leak.Dict] cx, S.Loads cx → Code.CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced False
```

### C9 · `Sylvanite.Claim.ver`

`SOUNDNESS.md:112` lists A1, A4, A5, for target clients T6. Statement in `lean/Challenge/Rom.lean:110–137`, placeholder on line 138. Implementation in `lean/Sylvanite/Solution/Rom.lean:121–152`, signature through line 148. See `lean/claims.lock:306` and the supplied rendering at `results/statements.md:594–677`.

```lean
theorem ver (s : SuiteId) (v : s.row.verifiable) (twice h) (R : ℕ) : let S := s.row; let Γ := S.game twice h
    -- verifiability and uniqueness
    (∀ A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
      Γ.verif R A ≤ R / 2 ^ S.e + S.client n.start T) ∧
    (∀ A n T, AtClients A n → n.work + 2 ^ 14 * n.finish + R ≤ T →
      Γ.uniq R A ≤ R / 2 ^ S.e + S.client n.start T) ∧
    -- exact simulation
    (∀ A n T, AtClients A n → n.work + R ≤ T →
      gap (Γ.clients R A) ((S.spec.simulated S.sim true).withClients R A true) ≤
        R / 2 ^ S.e + S.client n.start T) ∧
    -- POPRIV2
    (∀ A n T, Within A (fun _ => []) Pop2.calls n → n.work + R ≤ T →
      gap (Γ.clients R (Prod.fst <$> wrap (pairs false) A ([], fun _ => none)))
        (Γ.clients R (Prod.fst <$> wrap (pairs true) A ([], fun _ => none))) ≤
        R / 2 ^ S.e + 2 * S.client n.start T) ∧
    -- batches
    (∀ (m b b' : ℕ) A n T, b < m → b' < m → Within A (fun _ => []) Batch.calls n → n.work + R ≤ T →
      gap (Γ.clients R (Prod.fst <$> wrap (batch m b) A {}))
        (Γ.clients R (Prod.fst <$> wrap (batch m b') A {})) ≤ R / 2 ^ S.e + 2 * S.client n.start T) ∧
    -- UNLINK, for inputs drawn from `D` with one length for each head
    (∀ (m : ℕ) (D : Head → PMF Bytes) (len : Head → ℕ) A n T, (∀ x, ∀ y ∈ (D x).support, y.length = len x) →
      Within A (fun _ => []) Unlink.calls n →
      let wins := Γ.clients R ((fun o => decide (o.2.hidden = some o.1)) <$> wrap (unlink D S.P.nMain m) A {})
      (n.work + R ≤ T → wins ≤ (m : ℝ≥0∞)⁻¹ + (R / 2 ^ S.e + S.client n.start T)) ∧
      (n.work ≤ T → wins ≤ (1 + S.P.nMain * (R * (257 / 256 / 2 ^ S.e))) / m + S.client n.start T)) ∧
    -- target clients among others, with traces at the constants of `traced`
    ∀ [Leak.Dict] cx, S.Loads cx →
      Code.CrowdT S.D cx S.lo S.hi (2 ^ 20) S.traced S.verifiable ∧ Code.CrowdUnlinkT S.D cx S.lo S.hi (2 ^ 20) S.traced
```

### C10 · `Sylvanite.Claim.qomu`

`SOUNDNESS.md:113` lists A1-A5, A8. Statement in `lean/Challenge/Qrom.lean:40–55`, placeholder on line 56. Implementation in `lean/Sylvanite/Solution/Qrom.lean:46–62`, signature through line 61. See `lean/claims.lock:299` and the supplied rendering at `results/statements.md:679–774`.

```lean
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]
theorem qomu (s : SuiteId) (twice h) (M : Reg Bytes) (pk π κ₁) (κ₂ : M.D ↪ K₂) :
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let U := s.q.thin pk
    -- no direct evaluation, no honest session
    (∀ A n T, AtServers A n → 0 < n.key → n.value = 0 → n.session = 0 → n.close = 0 →
      n.hash + 2 ^ 43 * (n.key + n.upkeep) + 2 ^ 11 * n.eval + 2 ^ 3 * n.check + 2 ^ 10 ≤ T →
      let B := S.D.forger noAttempt n.key A
      Γ.servers (S.qspec.omu A) ≤
        k.qserver s.q.g (hardSum S.P (U.play (K₁ := K₁) κ₁ κ₂ T B)) n.key n.eval n.sharp T ∧
      U.Uses B (2 ^ 42) T (2 ^ 32 * T) n.eval ((2 * S.P.nMain + S.P.nChk) * n.eval + n.check + 1) ∧ U.Plain B A) ∧
    -- all calls
    ∀ A n u T, AtServers A n → n.key = u + 1 → n.work + 2 ^ 11 * n.session ≤ T →
      let B := U.seekOmu s.q.T π noAttempt u A
      Γ.servers (S.qspec.omu A) ≤
        k.qfind (U.assumed κ₁ κ₂ n.hash B) ((n.check + 1) / 2 ^ num(digestBits)) n.key n.few n.heard T +
        n.key * (k.qseen n T + derived n.key T) + derived n.key T ∧
      U.Frugal B A T n.ops n.eval (n.symbols S.Z + (n.eval * S.P.nMain + 1))
```

### C11 · `Sylvanite.Claim.qprf`

`SOUNDNESS.md:114` lists A1-A5, A8. Statement in `lean/Challenge/Qrom.lean:64–84`, placeholder on line 85. Implementation in `lean/Sylvanite/Solution/Qrom.lean:70–92`, signature through line 90. See `lean/claims.lock:300` and the supplied rendering at `results/statements.md:776–919`.

```lean
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]
theorem qprf (s : SuiteId) : ∃ tags : QPrf.TS.Tags s.q.T, ∀ (twice h) (M : Reg Bytes) (pk π),
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let U := s.q.thin pk; let G := s.q.T
    (∀ pick κ₁ κ₂ κ₃, let Y := U.simulator (K := K₃) G π noAttempt tags pick κ₃
      let dist := U.dist (M := M) (α := Bool) (K₁ := K₁) (K₂ := K₂) G π κ₁ κ₂ (.plain G) k
      -- pseudorandomness
      ((∀ u V, (Y u V).Cheap (u + 1)) ∧
      ∀ A n q u (e a : ℕ+) V, AtServers A n → Aims A q → n.key = u + 1 → n.eval ≤ e → n.aim q ≤ a →
        n.work + 2 ^ 11 * n.session ≤ V →
        let B := G.restS (upA G.β.lower askStr (seeing (Srv.relabel noAttempt) A))
        let d := dist u B e a n.few n.heard V + rt n.key / 2 ^ 115
        Γ.servers A ≤ (rt (S.qspec.ideal (Y u a).simulator A true) + d) ^ 2 + k.qseen n V ∧
        gap (Γ.servers A) (S.qspec.ideal (Y u a).simulator A true) ≤ 2 * d + k.qseen n V ∧
        U.FrugalM G π (.plain G) u B A V n.ops n.eval) ∧
      -- passwords
      ∀ g p A n q u (e a : ℕ+) V, Within A Pw.srvCalls Pw.cliCalls n → Aims A q → n.key = u + 1 →
        n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V →
        let B := G.restS (pwPlain G.sim g (upA G.β.lower askStr (seeing (Pw.relabel noAttempt) A)))
        Γ.pw g p A ≤ (rt p + dist u B e a n.few n.heard V) ^ 2 + k.qseen n V + k.qvictim n V ∧
        U.FrugalM G π (.plain G) u B A V n.ops n.eval) ∧
    -- passwords, by a search under one key
    ∀ κ₁ (κ₂ : M.D ↪ K₂), U.GuessingOne (K₁ := K₁) κ₁ κ₂ Γ k (U.seekPw G π noAttempt)
```

### C12 · `Sylvanite.Claim.qpriv`

`SOUNDNESS.md:115` lists A1, A4, A5, for target clients T6. Statement in `lean/Challenge/Qrom.lean:92–113`, placeholder on line 114. Implementation in `lean/Sylvanite/Solution/Qrom.lean:99–126`, signature through line 120. See `lean/claims.lock:301` and the supplied rendering at `results/statements.md:921–992`.

```lean
variable {K₁ K₂ K₃ : Type} [LinearOrder K₁] [LinearOrder K₂] [LinearOrder K₃]
theorem qpriv (s : SuiteId) (twice h) (M : Reg Bytes) :
    let S := s.row; let k := S.plain; let Γ := S.qgame twice h M; let X := S.qclients
    -- laws of the specification for every hash function, which tie the function of a key and the simulated clients to the scheme
    (∀ H, S.qspec.Consistent H ∧ S.qspec.Verifies H ∧ X.Names H ∧ X.NamesShort H ∧ S.qspec.LoadsAlike H) ∧
    -- POPRIV1
    (∀ A n T, Within A Pop1.calls (fun _ => []) n → n.work + 2 ^ 11 * n.session ≤ T →
      gap (Γ.servers (Prod.fst <$> wrap (trans false) A ())) (Γ.servers (Prod.fst <$> wrap (trans true) A ())) ≤
        2 * k.qmade n.session (n.light 12) T) ∧
    -- left or right input
    (∀ A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight false) A []))
        (Γ.clients ⊤ (Prod.fst <$> wrap (leftRight true) A [])) ≤ 2 * k.qsessions n.start (n.light 12) T) ∧
    -- simulated clients
    (∀ lim A n T, AtClients A n → n.work ≤ T →
      gap (Γ.clients lim A) ((S.qspec.simulated X false).withClients lim A true) ≤ k.qsessions n.start (n.light 12) T) ∧
    -- keys
    (∀ A n T, AtClients A n → n.work ≤ T → Γ.key A ≤ k.qsessions 0 (n.light 12) T) ∧
    -- verifiability, uniqueness, exact simulation, POPRIV2, batches, unlinking
    (S.verifiable → QVerifiable Γ S.qspec X k 12 ∧ UnlinkQrom Γ S.P.nMain 0 12 k) ∧
    -- target clients among others, with traces at the constants `qtraced`
    ∀ [Leak.Dict] cx, S.Loads cx → QCrowdT S.D cx S.lo S.hi (2 ^ 20) S.qtraced (S.verifiable = true) 12 M ∧
      (S.verifiable → CrowdUnlinkQ S.D cx S.lo S.hi (2 ^ 20) S.qtraced 12 M)
```

### C13 · `Sylvanite.Claim.traced`

`SOUNDNESS.md:116` specifies the dependencies of the extended claims plus T6. Statement in `lean/Challenge/Traces.lean:28–47`, placeholder on line 48. Implementation in `lean/Sylvanite/Solution/Traces.lean:36–59`, signature through line 55. See `lean/claims.lock:304` and the supplied rendering at `results/statements.md:994–1119`.

```lean
theorem traced (s : SuiteId) : ∃ tags : QPrf.TS.Tags s.q.T, ∀ [Leak.Dict] cx, s.row.Loads cx →
    let S := s.row; let c := 2 ^ 20
    TracedRefines S.D cx S.lo S.hi c ∧ SecureT S.D cx S.lo S.hi c S.traced ∧
    -- the hash calls of the simulator for POPRF, before the traces are completed
    Headline.CheapL S.D ∧
    (S.verifiable → VerifiableT S.D cx S.lo S.hi c S.traced ∧
      ∀ m, UnlinkRom (tracedPlay S.D cx m) S.P.nMain c S.traced) ∧
    -- quantum random oracle
    ∀ M, let k := S.qtraced; let Q := s.q
    (∀ pk, let U := Q.thin pk
      -- forgery without direct evaluation or sessions; privacy, simulated clients, keys
      (∀ κ₁ κ₂, QSecureT S.D cx S.lo S.hi c k 12 Q.g M (U.reds (K₁ := ℕ) (K₂ := ℕ) κ₁ κ₂ S.D.forgerL)) ∧
      -- forgery with all calls; passwords, by a search under one key
      (∀ π κ₁ κ₂, QSeekT S.D cx S.lo S.hi c k M (Count.heardAt c) U κ₁ κ₂ (Q.seekOmuT pk π) (Q.seekPwT pk π)) ∧
      -- pseudorandomness; passwords
      ∀ p π κ₁ κ₂ κ₃, QStopT S.D cx S.lo S.hi c k M (Count.heardAt c) U Q.T π κ₁ κ₂ Q.makerL
        (QPrfL.prfOn S.shows Q.T) (QPrfL.guessOn S.shows Q.T) (QPrfL.simulatorT (K := ℕ) S.shows Q.T U π tags p κ₃)) ∧
    -- verifiability and unlinking
    (S.verifiable → QVerifiableT S.D cx S.lo S.hi c k 12 M ∧
      ∀ m, UnlinkQrom (qtracedPlay S.D cx M m) S.P.nMain c 12 k)
```

### C14 · `Sylvanite.Claim.perm`

`SOUNDNESS.md:117` lists A2-A7, T6. Statement in `lean/Challenge/Keccak.lean:33–53`, placeholder on line 54. Implementation in `lean/Sylvanite/Solution/Keccak.lean:40–65`, signature through line 60. See `lean/claims.lock:296` and the supplied rendering at `results/statements.md:1121–1205`.

```lean
theorem perm (s : SuiteId) (l : ℕ) : let S := s.row
    -- the sponge is SHAKE256 at Keccak-f, and indifferentiable from a random oracle
    (Shake.sponge.hash Shake.keccakPerm = Hash.shakeBlock ∧ Shake.sponge.Indiff l slack) ∧
    -- without traces
    (∀ twice, 2 ^ 15 ≤ l → let Γ := permPlay S.D S.rust.id twice
      ShipsKeccak S.D S.rust.id twice ∧ S.D.SecureP l noAttempt Γ S.plain ∧
      (S.verifiable → S.D.VerifiableP l noAttempt Γ S.plain) ∧
      DefinedP l Γ S.spec S.plain S.Allowed S.blindBits S.tagBits ∧
      ∀ q T, q + 2 ^ 42 ≤ T →
        (∀ A, (∀ seed pk, Shake.sponge.Bounded l (A seed pk) q) →
          Shake.sponge.honestFails (fun π => S.api twice (.perm π)) S.Allowed A ≤ s.runFails q T + slack (q + 2 ^ 57)) ∧
        ∀ A, Shake.sponge.Bounded l A q →
          Shake.sponge.blindFails (fun π => S.api twice (.perm π)) S.Allowed A ≤ s.blindFails q T + slack (q + 2 ^ 57)) ∧
    -- with traces, those of the sponge included
    ∀ cx, S.Loads cx → 2 ^ 17 ≤ l →
      (∀ o, let E := completeP cx S.P S.lo S.hi (2 ^ 20) o; let Γ := tracedPermPlay S.D cx.s.id o
        RefinesTraced S.D o cx S.lo S.hi (2 ^ 20) ∧ ShipsTraced S.D cx.s.id o ∧
        S.D.SecurePT E (2 ^ 20) l Γ S.traced ∧
        (S.verifiable → S.D.VerifiablePT E (2 ^ 20) l Γ S.traced ∧
          UnlinkTight Γ (fun A n N => WithinP l A (fun _ => []) Unlink.calls n N) S.P.nMain (2 ^ 20) S.traced slack)) ∧
      DefinedPT S.D cx S.lo S.hi (2 ^ 20) S.traced S.blindBits S.tagBits l
```

### C15 · `Sylvanite.Claim.time`

`SOUNDNESS.md:118` lists A1-A8, T6, T7. Statement in `lean/Challenge/Time.lean:31–40`, placeholder on line 41. Implementation in `lean/Sylvanite/Solution/Time.lean:55–71`, signature through line 64. See `lean/claims.lock:302` and the supplied rendering at `results/statements.md:1207–1245`.

```lean
theorem time (s : SuiteId) : let S := s.row; let id := S.rust.id
    -- random oracle, at two sets of step costs
    (∀ twice h r, r = S.rates ∨ r = S.rates.long → S.D.Sharp r id s.conf noAttempt (S.game twice h) S.plain) ∧
    -- random permutation
    (∀ twice (d : Usize), 2 ^ 15 ≤ d.val → 136 * d.val < 2 ^ 30 →
      Data.SharpP S.rates.long d S.D id s.conf noAttempt (permPlay S.D id twice) S.plain) ∧
    -- quantum random oracle; operations and hash calls added by computing the traces
    ∀ (M : Quantum.Reg Bytes) pk, (∀ K₁ K₂ [LinearOrder K₁] [LinearOrder K₂], OnLists (s.q.thin pk) s.q.T M K₁ K₂) ∧
      ∀ [Leak.Dict] cx, S.Loads cx →
        QBriskT cx S.lo S.hi (2 ^ 20) M (s.q.thin pk) S.P S.D.forgerL ∧ QAddsT cx S.lo S.hi (2 ^ 20) M S.P
```

### C16 · `Sylvanite.Claim.ind`

`SOUNDNESS.md:125` lists A1, A4-A6, T6. Statement in `lean/Challenge/Clients.lean:83–87`, placeholder on line 88. Implementation in `lean/Sylvanite/Solution/Clients.lean:16–21`, signature through line 20. See `lean/claims.lock:293` and the supplied rendering at `results/statements.md:1247–1279`.

```lean
theorem ind (s : SuiteId) {cx} (e : s.row.Loads cx) : let S := s.row; let c := 2 ^ 20
    (∀ [Leak.Dict], IndT Blinding S.traced S.verifiable S.D cx S.lo S.hi c) ∧
    (∀ [Leak.Dict] M, QIndT Blinding S.qtraced S.verifiable S.D cx S.lo S.hi c 12 M) ∧
    -- Keccak-f is a random permutation, and hash inputs fit in `l` blocks
    ∀ l, 2 ^ 17 ≤ l → IndP Blinding S.traced S.verifiable S.D cx S.lo S.hi c l
```

### C17 · `Sylvanite.Claim.client`

`SOUNDNESS.md:126` lists A1, A4, A5, A12, T5. Statement in `lean/Challenge/Clients.lean:98–99`, placeholder on line 100. Implementation in `lean/Sylvanite/Solution/Clients.lean:31–33`, signature through line 32. See `lean/claims.lock:285` and the supplied rendering at `results/statements.md:1281–1293`.

```lean
theorem client (s : SuiteId) : let S := s.row
    Shipped.ShipsRom S.D S.rust.id S.verifiable S.plain ∧ ∀ M, Shipped.ShipsQrom S.D S.rust.id S.verifiable S.plain 12 M
```

### C18 · `Sylvanite.Claim.tok`

`SOUNDNESS.md:127` lists A1-A5, A7-A10, A12, T5. Statement in `lean/Challenge/Tokens.lean:149–163`, placeholder on line 164. Implementation in `lean/Sylvanite/Solution/Tokens.lean:38–58`, signature through line 52. See `lean/claims.lock:303` and the supplied rendering at `results/statements.md:1295–1335`.

```lean
theorem tok :
    (∀ s : SuiteId, let S := s.row; let Q := s.q; let id := S.rust.id
      (S.verifiable → ∃ k, IsType S.C.id k) ∧ ∀ k, IsType S.C.id k →
      -- random oracle; honest runs
      Ships S.D id k S.plain ∧ Visits S.D id k (1 / 2 ^ (S.blindBits - 1)) ∧
      -- quantum random oracle: clients, unlinking and tokens accepted twice, then forgery with reductions on lists
      (∀ M, QShips S.D id k S.plain M 12 ∧ ∀ pk π, Tok.QListsShip k S.plain Q.g M S.D id (Q.pair pk π Code.noAttempt)) ∧
      -- any hash function
      OnceAlways S.D id k) ∧
    -- the origin's challenges and tests; calls that return
    (Challenges ∧ InForce ∧ Admission ∧ TestsReturn ∧ MirrorReturns) ∧
    -- lists of keys; `s` bounds the lead of clocks and `g` the age of copies on receipt, in seconds
    (open Tok.Keys in Selection ∧ Listed ∧ MirrorRules ∧ NoRefusal ∧ (∀ s g, s + g ≤ 86400 → OneKey s g) ∧ UpdatedSound) ∧
    -- the client's machine under any events: what precedes a request, its body, one try, addresses, tokens presented, sites
    open Tok.Runs in BlindOk ∧ PostOk ∧ OneTry ∧ Silent ∧ UrlOk ∧ ShowOk ∧ SiteRule
```

### C19 · `Sylvanite.Claim.desk`

`SOUNDNESS.md:128` lists A1, A4, A5, A10, A12, T5. Statement in `lean/Challenge/Tokens.lean:174–191`, placeholder on line 192. Implementation in `lean/Sylvanite/Solution/Tokens.lean:68–91`, signature through line 85. See `lean/claims.lock:288` and the supplied rendering at `results/statements.md:1337–1378`.

```lean
theorem desk :
    (∀ (s : SuiteId) k, let S := s.row; IsType S.C.id k →
      TokensInd S.D S.rust.id k S.plain ∧ ∀ M, TokensQInd S.D S.rust.id k S.plain M 12) ∧
    -- The ideal client, for every simulator: keys, anonymity sets, numbers of states, what lasts, tries, forgetting, late objects, the offset.
    (∀ {Q R} {M : Model Q R} {G RG Λ} (F : Tok.Desk.Feed Λ) l D P k (Y : Tok.Desk.Simulation M G RG) w o, 86400 ≤ P → open Tok.Desk in
      (OneKey F l D P k Y w o ∧ Anonymous F l D P k Y ∧ Crowds F l D P k Y ∧ Counted F l D P k Y ∧ Lasts F l D P k Y ∧
        OneTry F l D P k Y ∧ Forgets F l D P k Y ∧ Expires F l D P k Y) ∧
      Finite Mem ∧ StartReads P ∧ StartBlind D P ∧ OpensBlind D P ∧ GoBlind F l D P k ∧ LeadShows P) ∧
    -- With its own simulator: tokens reported were added, and a request follows the mark.
    (∀ {Q R} {M : Model Q R} {Leak Dev Λ} (F : Tok.Desk.Feed Λ) l D P k ok code (one : Dev) short, open Tok.Desk in
      let Y := simulation l D P k ok code one short M Leak; Reports F l D P k Y ∧ Posts F l D P k Y) ∧
    -- The hypotheses are met by one list for life, and by dated versions of one history that a publisher checks with mirror.rs at the
    -- clients' window, its clock L ahead; under them, within a period all files in date give the same key and address.
    Tok.Desk.OneListSound ∧ Tok.Desk.PublishedSound ∧ Tok.Desk.LawfulAlike ∧ Tok.Desk.Dates ∧
    -- No step asks for coins more than 17 times.
    (∀ {T K St Sk E} (I : sylvanite_core.scheme.Scheme T K St Sk E) code k [sylvanite_core.Hasher] [Tok.Ind.Secrets], Tok.Desk.Rounds k I code) ∧
    -- At the scheme of the game, `open`, `start`, `resume` and `inner` of desk.rs do not panic.
    ∀ O [Hashing O] code k [Tok.Ind.Secrets], Tok.Desk.Returns k Impl.Scheme.plain code
```

### C20 · `Sylvanite.Claim.harden`

`SOUNDNESS.md:129` lists A1-A5, A7, A11, A12, T5. Statement in `lean/Challenge/Hardening.lean:187–238`, placeholder on line 239. Implementation in `lean/Sylvanite/Solution/Hardening.lean:45–126`, signature through line 96. See `lean/claims.lock:291` and the supplied rendering at `results/statements.md:1380–1517`.

```lean
theorem harden (s : PwId) : let S := s.row
    ∃ f : S.Follows, (∃ g : Given, g.Shipped S.rust.id) ∧ ∀ g : Given, let X := S.pw f g; let T := S.D.lazySpec.mapLeak noAttempt
    let o := S.plainTerm g.hard; let v := S.verTerm g.hard
    let work := Raid.raidWork (2 ^ 31) (2 ^ 42); let slip := slipErr romErr (2 ^ 31) (2 ^ 42)
    -- guessing and forging, data keys; the same with offline search; guessing and forging with Argon2id a random function
    let P [Raid.Channel] o :=
      YardPlay.RaidedOnCode X .rom o work romTwin romErr slip (Yard.thief X.shapes T g.hard) ∧
      YardPlay.GuardedOnCode X .rom o work romTwin romErr slip (Headline.swap g.hard X.shapes T) ∧
      YardPlay.RaidedOffOnCode X .rom o work romTwin romErr ∧ YardPlay.SealedOffOnCode X .rom o work romTwin romErr ∧
      YardPlay.StretchedOnCode X .rom o (Raid.Argon.argWork (2 ^ 31) (2 ^ 42)) romTwin Raid.Argon.argErr slip
        (Yard.thiefA X.shapes T g.hard)
    (@P .closed o ∧ (S.verifiable → @P .opened v ∧
      -- on the open channel behind honest failure counts, p_max counts once for each rejected response that they allow
      ∀ r u t₀ t₁, Window (r, r) t₀ t₁ →
        @YardPlay.KeptOnCode .opened X _ .rom (v.cap (units 1 r u t₀ t₁)) work romTwin romErr r u t₀ t₁)) ∧
    (∀ [Raid.Channel],
      -- these games on the code never crash and are those of Spec/Passwords/Yard*
      (∀ rates (t : Final.Bytes) n p, t.length < 2 ^ 20 →
        let r := ratesV rates
        X.Same .rom (YardPlay.onGuessing X rates t n p) (Yard.guessing X.shapes r t n p) ∧
        X.Same .rom (YardPlay.onForging X rates t n p) (Yard.forging X.shapes r t n p) ∧
        (∀ who b, X.Same .rom (YardPlay.onSealed X rates t who n p b) (Yard.sealed X.shapes r t who n p b)) ∧
        ∀ off, X.Same .rom (YardPlay.onGuessingOff X rates t off n p) (Yard.guessingOff X.shapes r t off n p) ∧
          X.Same .rom (YardPlay.onForgingOff X rates t off n p) (Yard.forgingOff X.shapes r t off n p) ∧
          ∀ who b, X.Same .rom (YardPlay.onSealedOff X rates t who off n p b) (Yard.sealedOff X.shapes r t who off n p b)) ∧
      -- verdicts, with any failure counts and behind honest ones
      (∀ rate u t₀ t₁, Window (rateV rate, rateV rate) t₀ t₁ →
        let δ b := romErr b.calls (work b)
        YardPlay.SureOnCode X .rom false rate u t₀ t₁ o δ o ∧
        (S.verifiable → YardPlay.SureOnCode X .rom true rate u t₀ t₁ v δ (v.cap (units 1 (rateV rate) u t₀ t₁)))) ∧
      -- the rules and the quotas for one password and for each tag: the code plays these games of the specification and wins
      -- them for every hash function; in the ROM the first quota bounds guesses
      X.Same .rom (RulesPlay.onCurrent X) (Rules.current X.shapes Rules.shipped) ∧
      (∀ A, Never .rom (RulesPlay.onCurrent X) A) ∧ YardPlay.Thrifty X .rom ∧ YardPlay.Drained X .rom ∧
      (∀ l : Limit, LimitPlay.Rationed X .rom l.J l.rate l.zero l.n l.t₀ l.t₁) ∧
      -- the queries of the reductions in the games at which the terms are taken
      (∀ r n p, S.Spares g.hard (Raid.guessing X.shapes r false n p) Raid.Op.weights ∧
        S.Spares g.hard (Raid.forging X.shapes r false n p) Raid.Op.weights ∧
        (∀ b, S.Spares g.hard (Raid.sealed X.shapes r false n p b) Raid.Op.weights) ∧
        S.Spares g.hard (Raid.guessing X.shapes r true n p).stretched Raid.Op.weights.stretched ∧
        S.Spares g.hard (Raid.forging X.shapes r true n p).stretched Raid.Op.weights.stretched ∧ ∀ t,
        (∀ off, S.Spares g.hard (Yard.guessingOff X.shapes r t off n p) Yard.Op.weights ∧
          S.Spares g.hard (Yard.forgingOff X.shapes r t off n p) Yard.Op.weights ∧
          ∀ who b, S.Spares g.hard (Yard.sealedOff X.shapes r t who off n p b) Yard.Op.weights) ∧
        ∀ firm, S.Spares g.hard (Yard.eye X.shapes r t firm).heeded Yard.Op.weights) ∧
      -- cutting oversized calls and keeping the failure counts stay within the budget
      ∀ α (o : Oprf Rom (Option Bool)) b T,
        (∀ η G RG (c : CodeGame η G RG α) w A, o.Covers w b T A → o.Covers w b T (c.clip A)) ∧
        ∀ r u t₀ t₁ (A : Adv Rom (Option Bool) _ _ α),
          o.Covers (Yard.Op.weights.timed u t₀ t₁) b T A → o.Covers Yard.Op.weights b T ((Yard.keeper r u t₀ t₁).adv A)) ∧
    -- honest keys have a shape and an honest run succeeds
    (g.Shipped S.rust.id → (∀ sk, ∃ x, X.shapes (X.S.ref sk) = some x ∧ x.verifiable = S.verifiable) ∧ Carries X)
```

### C21 · `Sylvanite.Claim.hidden`

`SOUNDNESS.md:130` lists A1, A4, A5, A11, A12, T5. Statement in `lean/Challenge/Hardening.lean:253–273`, placeholder on line 274. Implementation in `lean/Sylvanite/Solution/Hardening.lean:140–181`, signature through line 160. See `lean/claims.lock:292` and the supplied rendering at `results/statements.md:1519–1563`.

```lean
theorem hidden (s : PwId) : let S := s.row
    ∃ f : S.Follows, ∀ g : Given, let X := S.pw f g
    -- a malicious service, without records or calls to the web server
    (∀ l : Limit,
      l.Blinds X .rom (freePlain S.plain 0) (Harden.rogueWork (2 ^ 31) (2 ^ 42)) (romErr 0) ∧
      (S.verifiable → l.Undenied X .rom (freeVer S.plain 0)) ∧ ∀ M,
      l.Blinds X (slicesQ M) (qfreeOprf M S.plain false) (Harden.rogueWork 57 (2 ^ 47)) (qromErr 0) ∧
      (S.verifiable → l.Undenied X (slicesQ M) (qfreeOprf M S.plain true))) ∧
    (∀ n t r, Window (rateV r, rateV r) 0 t → ∃ l : Limit, l.n = n ∧ l.rate = r ∧ l.t₀ = 0 ∧ l.t₁ = t) ∧
    -- simulation and exchange of accounts
    AccountPlay.OnCode X .rom (freePlain S.plain 0) (Harden.rogueWork (2 ^ 31) (2 ^ 42)) (accountErr romErr) ∧
    (∀ M, AccountPlay.OnCode X (slicesQ M) (qfreeOprf M S.plain false) (Harden.rogueWork 57 (2 ^ 47)) (accountErr qromErr)) ∧
    -- whether a name has a record; the same behind the quota of an honest service
    ProbePlay.OnCode X .rom probeWork probeRom ∧ (∀ M, ProbePlay.OnCode X (slicesQ M) probeWork probeQrom) ∧
    ProbePlay.Refilled X .rom probeWork probeRom ∧ (∀ M, ProbePlay.Refilled X (slicesQ M) probeWork probeQrom) ∧
    -- what the leakage can hold; handles are drawn; the games on the code never crash and are those of the specification
    Account.Told ∧ Probe.Drawn ∧ ∀ (M : Model Final.Bytes H) (N : M.Slices),
      (∀ r, Account.Unsplit (M := M) (Leak := Option Bool) X.shapes r) ∧
      Account.Unmarked (M := M) (Leak := Option Bool) X.shapes ∧
      (∀ l : Limit, l.Plays X N) ∧ X.Same N (AccountPlay.onPorter X) (Account.clients X.shapes).game ∧
      ∀ b j, X.Same N (ProbePlay.onProbe X b j) (Probe.probing X.shapes b j)
```

### C22 · `Sylvanite.Claim.uc`

`SOUNDNESS.md:119` lists A1-A5, A7. Statement in `lean/Challenge/Simulation.lean:40–52`, placeholder on line 53. Implementation in `lean/Sylvanite/Solution/Simulation.lean:21–44`, signature through line 33. See `lean/claims.lock:305` and the supplied rendering at `results/statements.md:1565–1610`.

```lean
theorem uc (s : SuiteId) : let S := s.row; let id := S.rust.id
    -- the calls of both simulators; servers release their own keys only
    Code.Frugal S.D id ∧
    (∀ free Leak (E : Uc.Env Rom free Leak Bool), (∀ m, Uc.sealed m (Uc.pinned E) = Uc.pinned (Uc.sealed m E)) ∧
      (∀ n, Within E Uc.Call.srvCalls Uc.Call.cliCalls n → Within (Uc.pinned E) Uc.Call.srvCalls Uc.Call.cliCalls n) ∧
      ∀ w n, Model.Calls E w n → Model.Calls (Uc.pinned E) w n) ∧
    -- authenticated responses, any responses, the verifiable functionality
    Code.SimulatesSealed S.D id S.plain ∧ (S.P.nMain = 1 → Code.Simulates S.D id S.plain) ∧
    (S.verifiable → Code.SimulatesVerifiable S.D id S.plain) ∧
    -- Fig. 3 of JKX18 as amended, for one key, tag and input length
    (S.P.nMain = 1 → ∀ twice h free, (∀ b, free b → Uc.Untouched S.C b) →
      Uc.Jkx.Fig3 (Z := S.C.suite _) (free := free) (Code.ucReal S.D id twice h) S.spec (S.D.ucSim.mapLeak Code.noAttempt) S.setup
        (S.D.ucRed Code.noAttempt) S.plain S.Allowed fun t => s.runFails 0 (2 ^ 42) + t ^ 2 / 2 ^ num(digestBits - 3))
```

## Appendix B · Selected supporting theorem types

The excerpts retain relevant section variables. The source namespace and local open declarations supply the remaining notation.

### `Sylvanite.Privacy.lemma1`

`lean/Sylvanite/Proof/Math/Privacy/Lemma1.lean:131, 135–140`

```lean
variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]
theorem lemma1 {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1) (Q : Matrix D D ℝ) (hQ : Q.PosDef)
    (hle : ∀ x, x ⬝ᵥ Q *ᵥ x ≤ (x ⬝ᵥ x) / η ^ 2) (c : D → ℝ) :
    ENNReal.ofReal ((1 - eps1 η) ^ Fintype.card D / √Q.det) ≤
        ∑' a : D → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ∧
      ∑' a : D → ℤ, rho (((fun i => (a i : ℝ)) - c) ⬝ᵥ Q *ᵥ ((fun i => (a i : ℝ)) - c)) ≤
        ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D / √Q.det)
```

### `Sylvanite.Privacy.lemma1_shift`

`lean/Sylvanite/Proof/Math/Privacy/Lemma1.lean:131, 197–204`

```lean
variable {D K : Type*} [Fintype D] [DecidableEq D] [Fintype K]
theorem lemma1_shift {η : ℝ} (hη : 0 < η) (hε : eps1 η ≤ 1) (L : Matrix K D ℝ)
    (hinj : ∀ x, L *ᵥ x = 0 → x = 0)
    (hle : ∀ n : D → ℤ, ∑ k, (L *ᵥ fun i => (n i : ℝ)) k ^ 2 ≤ sqNorm n / η ^ 2) (b : K → ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ c : D → ℝ,
      ENNReal.ofReal ((1 - eps1 η) ^ Fintype.card D * C) ≤
        ∑' n : D → ℤ, rho (∑ k, ((L *ᵥ ((fun i => (n i : ℝ)) + c)) k + b k) ^ 2) ∧
      ∑' n : D → ℤ, rho (∑ k, ((L *ᵥ ((fun i => (n i : ℝ)) + c)) k + b k) ^ 2) ≤
        ENNReal.ofReal ((1 + eps1 η) ^ Fintype.card D * C)
```

### `Sylvanite.Math.Projection.projection_bound`

`lean/Sylvanite/Spec/Lemmas/Math/Projection/Bound.lean:22–27`

```lean
theorem projection_bound {κ ι Ω : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype Ω] {e : Ω → ℤ} (he : IsBin1 e) {t c μ : ℝ} (ht : 0 < t) (hc : 0 < c)
    (hG : Good t c μ) {q : ℕ} {B : ℝ} (hB : 0 < B) (hq : c * B ≤ q) (x : ℝ)
    (s : ι → ZMod q) (hs : B ^ 2 ≤ normSq s) (y : κ → ZMod q) :
    prob (fun ρ : κ → ι → Ω => (normSq (project e ρ s y) : ℝ) ≤ x * B ^ 2)
      ≤ exp (t * x) * μ ^ Fintype.card κ
```

### `Sylvanite.Nizk.card_bad_subsets`

`lean/Sylvanite/Spec/Lemmas/Math/Nizk/Subsets.lean:8, 60–61`

```lean
variable {F : Type} [Field F] {pt : ℕ → F}
theorem card_bad_subsets (E : Finset ℕ) : ∀ (k : ℕ) (v : ℕ → F), Set.InjOn pt E → ¬ Cw pt k v E →
    (E.card - 1).choose k ≤ ((powersetCard (k + 1) E).filter fun S => ¬ Cw pt k v S).card
```

### `Sylvanite.Sponge.indiff`

`lean/Sylvanite/Proof/Math/Sponge/Indiff.lean:5–6, 9`

```lean
variable {M R C : Type} (S : Sponge M R C) [DecidableEq M] [Fintype R] [Fintype C] [Nonempty R]
  [Nonempty C] [DecidableEq R] [DecidableEq C]
theorem indiff (l : ℕ) : S.Indiff l fun N => (N : ENNReal) ^ 2 / Fintype.card C
```
