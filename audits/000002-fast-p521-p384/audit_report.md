# Lean 4 claim-vs-proven audit · 000002-fast-p521-p384

**Verdict.** The checked mathematics supports the principal formula, recoding, curve and protocol claims within the hypotheses below. I verified a distinction between two layout checks and a shorter proof of the seven-product doubling. **I found no verified contradiction of a published theorem, undisclosed vacuous premise or implementation defect.** The distinction matters when reusing the checker. The published exact lists have a separate proof.

The result is a **partial independent build**. I compiled 386 of the note’s modules plus 96 imported modules and obtained successful `#check @…` and `#print axioms` results for 767 headline declarations. All 767 agreed with the supplied classifications. I did not reproduce the full assembly, C, Rust, Go or Sail builds, the independent kernel replays, or the timing measurements. The most important limitation for deployment is explicit in `SOUNDNESS.md:3–14,246–256,319,352–374`. The modeled observer constrains traces. Equal elapsed time on actual processors remains an approximate assumption. The ECDH and ECDSA results concern correctness, with no claimed scheme-security reduction.

## Evidence and how to read it

**Source root** `<repo>/notes/000002-fast-p521-p384`. All note paths are relative to this directory. Audit artifacts are relative to the results directory. Throughout, `N/` abbreviates `proofs/NistP/`. Archive members are identified by their unpacked paths, with the corresponding `proofs/generated/*.tar.xz` in the inventory. Lines are 1-based. All builds and audit files are under `<audit_root>/megaswarm_wave2_applied/000002-fast-p521-p384/results/`. No source files were written. I rechecked all loose Lean paths and contents against the inventory.

| Evidence | Scope |
|---|---|
| [Claim register](claims.md) | Both supplied documents, every nonblank line with its original number, plus theorem references resolved by file and name. The quoted claims are the authors’ statements. |
| [Main signatures](main-signatures.md) | 311 declarations, including theorem references from the claim tables and additional supporting results. Exact source headers, locations, and elaborated types where queried. |
| [All headline statements](signatures.jsonl) | 37,548 records with full names, statement text, hypotheses as written, source ranges, archive, claim, reported axiom class and index location. The authors designate these with `STATUS:`. They comprise 37,520 theorems and 28 definitions. |
| [Local results](checked.tsv) and [Lean output](axioms.log) | The 767 names whose types and axioms I independently queried. “Local” below means checked here. “Indexed” attributes the classification to the note. |
| [Files](inventory.tsv), [raw tokens](raw-keywords.tsv), [filtered tokens](keywords.tsv), [formula map](formula-map.tsv) | Machine inspection of every file, checksums, line locations, and the pairing of catalogue entries with correctness and cost statements. |

I used source scanning across all files and examined representative proofs, premises and definitions in detail. The scan is lexical, including comment and string filtering. It cannot infer every implicit hypothesis, evaluate generated declarations or establish transitive axiom closure. Header text inherits local notation, section variables, `include`, `omit` and typeclass context from the file. The local Lean types show those binders explicitly. The supplied index and `proofs/statements.txt` agree on all 37,548 names. This compares names without recomputing the authors’ environment-dependent statement hashes. See `proofs/scripts/theorems.py:13–45,60–96`, [scan.log](scan.log) and [annex.log](annex.log).

## 1. Proven mathematics

### Curves, coordinates, counts and lower bounds

| Claim and source | What the proof gives |
|---|---|
| Prime fields and orders, `SOUNDNESS.md:45` | **Local.** `NistP.n384_prime` and `NistP.n521_prime` have conclusions `params384.n.Prime` and `params521.n.Prime`. `NistP.P384` and `NistP.P521` are values of `Curve`, constructed in `N/Spec/P384.lean:10–35` and `N/Spec/P521.lean:10–35`. `N/Spec/Curve.lean:18–34,48–65` requires field and order primality, sizes, nonzero discriminant, a nonsingular base point and cardinality. It proves the finite base point is nonzero and every nonzero group element has order `n`. These facts are supplied by the constructions for these curves. |
| Catalogue, `README.md:7–10,24` and `SOUNDNESS.md:46` | **Indexed across all files.** I matched 659 formula names to 659 `.correct` and 659 `.cost` statements. Five correctness headers have no `Pt` type. They are `root_with_differences`, `root_with_inverse`, `four_differences`, `six_differences` and `slopes_38_sums_lanes`. See the five `False` rows in the formula map. This is a source count. I did not certify every generation step from the formula language. |
| Tangent doubling, `README.md:96–120` | **Local.** `NistP.Overview.tangent_double`, `N/Formulas/Overview.lean:42–59`, proves the displayed positive-sign update for valid finite `jacL` input, `2 ≠ 0`, `P + P ≠ 0` and the displayed equations. The catalogue uses a signed step, detailed below. `N/Formulas/DoublingRuns.lean:37–64` extends it to infinity and order two in the larger representation. |
| Slope plane, `README.md:122–141` | **Local.** `NistP.Overview.exists_plane` and `plane_eq_iff` at `N/Formulas/Overview.lean:99–101,133–140` give existence when `3P,4P` are nonzero and identify projectively equal states with a nonzero scaling of coefficients and marked affine point in characteristic other than 2 or 3. `NistP.Formulas.plane_dbl_w_4m4s.correct` at `N/Formulas/Doubling/PlaneDblW4m4s.lean:954–963` requires a valid state, `w = e0 + t`, program evaluation, `k' = k * (w - t) * F` and nonzero `6P,8P`. The other version is `N/Formulas/Doubling/PlaneDbl4m4s.lean:1585–1593`. `NistP.Formulas.Plane.run_of_prime`, `N/Formulas/DoublingRuns.lean:166–169`, handles any number of iterations for an initial state of prime order above 3. |
| Common denominators, `README.md:58–80,90–94,159–169` | **Local.** `NistP.tree_correct` and `tree_ne_zero_iff` require matching points and coordinates at an initial scale and `2 ≠ 0`. The final nonzero condition is equivalent to a nonzero initial scale and no equal or opposite pair through the first `n` levels. `ptLevel_iterate_sum` preserves the sum. See `N/Formulas/Levels/Tree.lean:32–52,126–153`. `NistP.Formulas.tree_8.correct` explicitly assumes all fourteen inequalities for seven pairs and returns a Jacobian representation, `N/Formulas/Common/Tree8.lean:671–697`. Final affine conversion is separate. The 72-product baseline, 39 versus 40/41 column comparison and alternative 47-product tree concern particular programs. |
| Costs and scheduling, `README.md:7–9,48,120,139` | **Locally recomputed.** [AuditProof.lean](AuditProof.lean) lines 29–37 checks 4M + 3S, 4M + 4S, 40M + 10S and both four-lane depth-two schedules by kernel evaluation on the programs. Compare `N/Formulas/Costs.lean:949–952,1284–1285,1447–1448` and `N/Formulas/Schedules.lean:277–282,331–336`. Additions and some small or fixed multipliers are free in the model, `N/Formulas/Cost.lean:3–9` and `N/Formulas/Rounds.lean:3–10`. The numbers do not express latency or total instructions. |
| Optimality, `README.md:120,139` and `SOUNDNESS.md:48` | **Local.** `NistP.LowerBound.isLeast_seven` is an `IsLeast (Enough …) 7` statement about specified free polynomial outputs, `N/Formulas/LowerBound/Seven.lean:315–325`. `eight_le_homogeneous` requires homogeneous factors and nonzero polynomial scale, `N/Formulas/LowerBound/HomogeneousScaled.lean:378–384`. `NistP.Curve.isLeast_seven_products` uses `DoublesOn`, allowing some zero output denominators but requiring a nontrivial result, `N/Formulas/LowerBound/CurveSevenScales.lean:217–225`. `NistP.LowerBound.four_le_degree_of_iterate` requires finite rational-function state, nonsingularity, a polynomial transition and fixed recovery valid for every iterate. The finite-point `2k` corollary for Jacobian output has `k ≤ 190` or `k ≤ 258`, `N/Formulas/LowerBound/Quotients.lean:146–153,244–250`. The indexed six-reduction optimum uses `EnoughSteps`, `N/Formulas/LowerBound/FixedCurve.lean:727–728`. |

### The signed doubling and a shorter proof

`NistP.Formulas.dbl_tangent_4m3s.correct` at `N/Formulas/Doubling/DblTangent4m3s.lean:325–336` has the following source signature under `{𝔽 : Type*} [Field 𝔽] [DecidableEq 𝔽]`.

```lean
theorem correct (h₂ : (2 : 𝔽) ≠ 0) (h₃ : (3 : 𝔽) ≠ 0)
    {a b X N Z L X' N' Z' L' : 𝔽}
    {P : Pt a b}
    (π_P : Rep.jacL P X N Z L)
    (ε : prog.eval [X, N, Z, L] = [X', N', Z', L'])
    (ξ_0 : (2 : ℤ) • P ≠ 0) :
    Rep.jacL ((-2 : ℤ) • P : Pt a b) X' N' Z' L'
```

`Rep.jacL` encodes `N = 2 y Z³` with `Z ≠ 0`, `N/Formulas/Repr.lean:29–31`. The program reverses the difference and the output ordinate relative to the README’s positive update, leaving `Z' = N Z`. This sign is deliberate, explicit in `formulas/catalogue/doubling/dbl-tangent-4m3s.formula:27` and explained in `writeup/02-doubling.md:75,103`. `Tangent.run` gives `(-2)^n`. The README identity and the signed catalogue theorem are compatible.

I proved the finite case again in `AuditProof.lean:14–27`. `NistP.Formulas.signedStep` reuses the generated `lines` lemma at lines 60–86 and the positive-sign identity, then negates the point. It needs only `h₂` among the characteristic hypotheses. It does not invoke `correct` or its generated auxiliary polynomial proofs. This simplifies this one derivation and removes `h₃` there. The other generated cases, general generator and iteration theorem retain their own hypotheses. [proof.log](proof.log) records the accepted code and axioms.

### Exceptional inputs and the exactness question

**Local.** The single exceptional number in `README.md:82–88` is the odd recoded `K`. The same exception has **two** original scalar preimages on P-384. `NistP.six_bits_384_iff` and `six_bits_384_equal`, `N/Scalar/WindowCases.lean:31–50`, prove the uncorrected chain fails for `k = 102` or `k = n − 102`, with equal final operands. `NistP.safe_avoid`, `N/Scalar/WindowMul.lean:31–42`, supplies the signed congruence for replacement by `2n − (n − 102)`. Lines 284–298 place P-521’s six-bit candidate above the range. No contradiction follows from counting the raw keys instead of their shared representative.

The scope is precise. `N/Scalar/WindowCases.lean:13–21` uses disjoint **nonempty** masks and a strict size bound. `NistP.oddOps_ok_iff`, `N/Scalar/WindowOdd.lean:236–238`, reads

```lean
theorem oddOps_ok_iff {n B K : ℕ} (hn : n % 2 = 1) (hodd : K % 2 = 1) (hK : K ≤ B) (w : ℕ) :
    ∀ ws : List ℕ, windowsFit n B (ws ++ [w]) = true →
      (ChainOk n (oddPrefix K (ws ++ [w]).sum) (oddOps K (ws ++ [w])) ↔ K ≠ n ∧ K ≠ badScalar n w)
```

`NistP.last_addition_of_le` at `N/Scalar/CombPlain.lean:185–187` gives the XOR criterion `K = n ^^^ 2 * M` for odd `K < n` with `K < 2^t`, `2M < 2^t` and `M ≤ n`. Other positions and layouts need their own checks. The fixed-base trees, the six-base variable comb and the four-part P-384 method use different conditions (`README.md:92–94,145–153`). See the locally checked `NistP.prog384x4_iff`, `N/Scalar/WindowCases.lean:160–165`, and the indexed `NistP.SmallBase.rows_secret`, `N/SmallBase/Math/Rows.lean:191–193`, whose premises include `Fits`, `Ahead`, a nonzero point and scale, `Begun` and `0 < k < n`.

**Executable counterexample to a stronger reading.** The layout paragraph in `writeup/06-exceptions.md:251–253` links to `accepts_sound`. For `[AddCommGroup A]` and variables at `N/Scalar/ScheduleSound.lean:752` the actual theorem `NistP.Sched.Schedule.accepts_sound` at lines 889–892 is

```lean
theorem Schedule.accepts_sound {S : Schedule} {goal : Goal} {E : List Nat}
    (h : S.accepts n R goal E = true) (hH : addOrderOf H = n) {T : Nat → Nat → A}
    (hT : S.TablesOk H T) (hlo : R.lo ≤ x) (hhi : x ≤ R.hi) :
    S.result T x = goal.eval x • H ∧ (x ∉ E → S.Safe T x)
```

The last implication allows extra entries in `E`. `N/Scalar/ScheduleCheck.lean:383–398` checks containment. [Boundary.lean](Boundary.lean) lines 9–37 prove a well-formed lookup followed by doubling over the additive group `ZMod 5`, with order 5, correct table, and `x = 2` in the range 1–3. The internal result is empty. Supplying `[2]` still succeeds and the step is safe at 2. The actual [output](boundary.log) is

```text
some []
true
'ScopeTest.paddedList' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

**Why the published lists stand.** `SOUNDNESS.md:50` also cites the separate exact test. `NistP.Sched.Schedule.exceptions_exact`, `N/Scalar/ExactSpec.lean:141–147`, requires `S.exceptions n r D k₀ cap = .exact K`, `addOrderOf H = n`, `(D : ℤ) • H = G`, correct tables and `k₀ ≤ k < n`. It concludes the signed result is `k • G` and **`S.Safe T (r.x n k) ↔ k ∉ K`**. I compiled `NistP.Sched.exact_on_code`, `N/Scalar/CombExactAll.lean:78–175`. Its 39 results contain 34 empty lists and five P-384 pairs (lines 91–111). See `axioms.log:3861,4281–4294,4498–4503`. The example refutes only a converse for `accepts`. It leaves the stronger exact test and those 39 results intact. Cite `exceptions_exact` alongside `exact_on_code` when asserting exactness. The mapping from external JSON or assembly to the corresponding Lean schedule is a separate obligation.

### Arithmetic and protocol results

- **Local — inversion and mixed radix.** `README.md:25–26` and `SOUNDNESS.md:52–53` distinguish sufficient counts from minima. For `Input b f g`, `f` is odd, `f ≤ 2^b`, `0 ≤ g` and `65536g ≤ 65537f`. `NistP.Inversion.halfDelta_zero` assumes `129b + 1 ≤ 56n` and `periodThree_zero` assumes `188b + 1 ≤ 71n`, `N/Inversion/Count.lean:18–26,79–80` and `N/Inversion/CountThree.lean:23–24`. For minima, `SlowZero` and `SlowUnit` use the narrower `g ≤ f`, with coprimality for the latter, `N/Inversion/CountLower.lean:17–23`. `halfDelta_521_least` gives thresholds 1200 and 1198, `N/Inversion/CountExact.lean:35–42`. The **indexed, compiler-dependent** 384-bit thresholds are 884 and 882, `N/Inversion/CountExact384.lean:26–47`. `NistP.Limbs.mixed_radix_ring` at `N/Field/MixedRadix.lean:204–212` assumes `0 < L` and `N.Coprime L`, realizes the product in `ℤ[t]/(t^L − 2)` and supplies the evaluation homomorphism modulo `2^N − 1`.
- **Local — bytes and standards.** `NistP.Curve.api_sign_verify`, `N/Protocol/Api.lean:173–177`, assumes successful signing and concludes successful public-key derivation and verification. `NistP.Tie.Nist.ecdh` at `N/Protocol/Standards/Sec1Thm.lean:342–347` assumes a `Nist T c` domain match and `int d = d'` for `d' : Interval T.n`. It gives the byte result through point parsing and the cofactor-DH equation. `Nist.sign_sec1` and `Nist.verify_sec1` inherit **`Digest T H M D`** via lines 154, 172 and 367–368. The former also takes key and nonce interval equalities, the latter two exact component lengths, lines 378–397. `N/Protocol/Standards/Link.lean:53–61` defines digest agreement at the derived integer and fixes the signing selection. The docstrings omit the digest premise. `SOUNDNESS.md:414` explicitly discloses it. See the full Lean type at `axioms.log:3501–3514`.
- **Local — standards coverage.** The note compares its executable definitions to selected formalized clauses of SEC 1, SP 800-186, SP 800-56A, FIPS 186-5, RFC 6979 and X.690, plus SHA-384/512, HMAC and SHAKE256 (`README.md:27`). The RFC comparison includes the hash and size premises and suitability of a candidate, `N/Protocol/Standards/Rfc6979Thm.lean:126–151`. See also `N/Protocol/Standards/Fips180Thm.lean:121–132`, `N/Protocol/Standards/Fips198Thm.lean:27–36`, `N/Protocol/Standards/Fips202Thm.lean:120–135` and `N/Protocol/Standards/X690Thm.lean:41–72`. These are equivalences to note 000014’s definitions. Fidelity to the prose standards remains T3.
- **Indexed — variable-time verification.** The checked recoder, half-size and compressed-point equations, precomputed multiples and fallback are model results. `NistP.Vartime.publicApi` requires `IsSum2`, `IsSum4`, `SoundSetup` and a `Shell C` supplying the complete path, `N/Protocol/VartimeApi.lean:579–582`. Rarity is distributional and assumes the specified constants, tables or short pairs. See `N/Protocol/RareSteps.lean:120–125`, `N/Vartime/Lattice/Share.lean:103–105`, `N/Vartime/Lattice/ShareEven.lean:32–34` and `SOUNDNESS.md:54–55,295–296,507`. There is no measured-code fallback rate theorem.

### Security bounds and their models

**Local — fixed batch.** `NistP.Vartime.batch_sound`, `N/Protocol/Batch.lean:89–108,145–149`, has inherited `[AddCommGroup A] [Fintype ι] [Fintype Ω] [DecidableEq ι]` and the following explicit statement.

```lean
theorem batch_sound [Nonempty Ω] (h : PrimeExponent n A) {D : ι → A} {j : ι} (hj : D j ≠ 0)
    {W : Form ι Ω} (hW : InjMod n (W j)) : share (Passes D W) ≤ 1 / Fintype.card Ω
```

`PrimeExponent` means prime `n` annihilating the entire group, `N/Protocol/PrimeGroup.lean:12–15`. The false defect is fixed, and successful weights for that index must be injective modulo `n`. Each weight sees its own random string. `share` counts uniformly over the product space. This is where independence enters. The indexed `NistP.Small.Extra.verdict_rare`, `N/Small/Extra/Rare.lean:51–53`, instantiates a verdict bound of `2^−128`. A5 and the exclusion of adaptive claims are explicit at `SOUNDNESS.md:178,307,380–388`.

**Local — example Schnorr only.** `NistP.Curve.Schnorr.reduction_bytes`, `N/Protocol/SchnorrSeeds.lean:637–657`, quantifies over finite nonempty uniform coins `Ω`, `u` uncorrupted users, a classical byte-game forger, signature budget `qs` and `q > 0`. With `L = C.bytes` and `η` the success probability of the specified reduction, the bound is

```text
ε ≤ qs q/n + q(1/n + 1/256^(L+32)) + √(q η)
    + (u+q)(1/2^256 + 1/n) + 2u(u+q)/256^L.
```

The oracle is a uniform finite function on bounded byte strings, seeds are uniform, contexts have at most 255 bytes and messages at most `B`. Long queries outside the domain receive zeros. The game counts hash, signing and answer steps. It permits unbounded computation between steps. See `N/Protocol/SchnorrSeeds.lean:41–80,645–648`, `N/Protocol/ByteGame.lean:19–45` and `N/Protocol/SchnorrRules.lean:69–74`. The game compares the returned byte signature to previous answers under the same public key and message. The inequality is a reduction. A computational security conclusion requires an external assumption about the reduction’s cost and success.

`NistP.Curve.Schnorr.verifyBatch_oracle`, `N/Protocol/SchnorrBatchOracle.lean:7–35,161–166`, bounds acceptance of a list with an invalid member by `2^−127 + q/2^256`. The list has at most `M` members. The 32 uniform verifier bytes are hidden until after selection, and the weight role uses a random table. `SOUNDNESS.md:14,56–63` identifies both games and the separate C testing and SHAKE256 scope. Nothing here establishes that a concrete hash is a random oracle. The full types and local axioms are in `axioms.log` ending at lines 2090, 2812, 2906 and 3078.

## 2. Implementation claims and their limits

Unless labeled local, the results in this section are **indexed and source-reviewed**. Each resolves to a formal model. The [claim register](claims.md) preserves the individual calls, compiler switches, named configurations and references. The following are the major claims and the points where their scope changes.

### Assembly and verification chain

- `README.md:29–35,189–198` and `SOUNDNESS.md:67–111` cover the default shared ELF assembly, thirteen backends, the selected bytecode programs, fourteen secret routines and two public floating-point routines. The secret contracts include the result or refusal, allowed memory, return convention, prescribed clearing and the modeled trace. Standalone secret routines assume `1 ≤ k < n`, suitable finite input where needed, a separate output and the specified machine mode. They do not themselves clear. Public routines omit secret timing and clearing. The stubs for the stricter x86 properties omit functional results. AArch64 has separate DIT, stack and return-address conditions. See lines 86–94 and 98–110 for PACE, CHOICE, aliases, scratch registers, margin, digest and table exceptions.
- `NistP.Small.X86.secret_ifma521`, `N/Small/X86/SecretIfma521.lean:124–130`, is stated in a section with `[Routines]`. Its source header is below. `Keeps` branches on the program’s secret flag, `N/Small/X86/Main.lean:12–14`. `SecretOver` existentially binds a contract and function, requiring validity, opening, return, wiping, scratch clearing and satisfaction for every input, `N/Small/Over.lean:8–12`. `Promise` quantifies over encodings and conditions its result on `Meets`, defined as `¬ ∀ r, Says C K ι i r` at `N/Small/Main.lean:107–114`. This guards the specification when it imposes an actual restriction. Obtain a concrete ECDH claim through `Promise.ecdh` with the size, program, words and inputs of `N/Small/Pinned.lean:171` onward.
- A routine example is `NistP.Small.X86.Mulx521By14.joined`, `N/Small/X86/Parts/JoinedMulx521By14.lean:20–22`. Given loaded text it provides a routines instance, dump validity, `Keeps` on the enumerated calls and paces and two text joins. The word-level theorem `NistP.Arith.check_sound` below was **locally checked**. Its caller must supply every callee contract and a positive certificate result. Neither a generic checker nor the example alone proves that all shipped objects match the source. `SOUNDNESS.md:628–653` maps those steps.
- `SOUNDNESS.md:234–244,416–450` reports a one-build transfer to patched Sail models of results, permitted accesses, return, saved registers and selected clearing. The AArch64 transfer stops at low 128-bit vector contents and excludes the interpreter frame. Go excludes `cpuModel`, `implementer` and `drainSlowly`. Timing is outside the transfer. `proofs/sail/results/report.txt:1–5,142–392` contains image counts and 251 standard-classified results. The record relies on a hash join. For example, `SailArm.Code.Small.carried_plain` in `proofs/sail/Transfer/Arm/CallsBase.lean:39–42` requires placement, a listed entry and the offered contract under a loaded view. See `proofs/sail/README.md:5–20,30–37`. Linked stepping and fault injection test instruction behavior and comparison machinery, leaving the observer to separate assumptions.

```lean
theorem secret_ifma521 {env : Env} (hl : Loaded env machine) : ∀ v < 16, ∀ i ∈ secrets, Keeps env machine P521 formatIfma521 (field "ifma521") (Dumps.ifma521.paced v) i
```

`N/Arith/Sound.lean:194–196`

```lean
theorem check_sound (F : Calls) (spec : Spec) (calls : List (Nat × Spec)) (f : Fn) (cert : List Cmd) (h : Final)
    (hc : ∀ e ∈ calls, e.2.Holds (F.fn e.1) (F.pre e.1))
    (H : check spec calls f cert h = true) : spec.Holds (f.eval F) (f.Pre F)
```

### C, Rust and Go

| Area | Scope of the statement and disclosure |
|---|---|
| C results | `README.md:201` and `SOUNDNESS.md:124–152,264–284` distinguish six main functions, initialization and two preparations. All-cases coverage is by families for selected CPU words below `2^32`, digest lengths and eight offsets under specified switches, normally with separate output. Tuned initialization has an offset exception. `NistP.Small.Text.Ifma521.any1_1_0`, `N/Small/Text/Ifma521Any0x0.lean:13–14`, concludes `AnswersAny` for one class. This expands to `∀ Y f J control, Obeys Y C D R X f → Leaves Y D J control → AnyWith Y C D X P a short`, `N/Small/Text/Any.lean:25–27`. Real-machine joins use `ForeignOn`, `N/Small/Across/Fitting.lean:16–23,520–522`, in listed cases, e.g. `N/Small/Across/Whole/Ifma521.lean:329`. Portable all-cases results require the specified x86-64 gcc build and long digests. Partial overlaps, most other switches and full portable preparation coverage fall outside. CPU selection, stamps, refusals, `prctl` request and Rust IR claims have separate limits at lines 142–152. |
| Translated Rust | `NistP.Small.Aeneas.crate_portable` requires `arch.offered.val = 0`. `Works cpu` requires construction for both curves and answers for `Made` structures, `N/Small/Aeneas/Main.lean:49–60`. `NistP.Small.Aeneas.Join.crate_x86` and `crate_a64` require offered values 35 and 2052 respectively, `Loaded` and `Extern` for the chosen fields, including the special public x86 case, `N/Small/Aeneas/Join/Served.lean:12–26`. `Extern` selects an ABI for each call, with entry and return conditions in `N/Small/Aeneas/Join/Extern.lean:38–45`. `as_mut` and `as_ref` must expose the same storage. Arrays and modeled Vec/Box have evidence, mutable slices are excluded from that evidence. Results exclude formatting, feature detection and `store_bypass` here. See `SOUNDNESS.md:113–122,570–576`. |
| Timing and residual data | `SOUNDNESS.md:154–169,265–291,546–553` restricts C or IR results to specified secrets, objects, calls and offsets. Status, public key and signature may be public. P-521 digests over 65 bytes may be public. The broad IR result covers the first three properties through 72 bytes for returning calls and assumes prior output public. The text example `NistP.Small.Text.Ifma521.any_time0`, `N/Small/Steady/TextIfma521.lean:24–25`, requires `Edge.Tame`, identifies functions 0, 2, 5 and a stand-in. `Quiet` at `N/Edge/QuietDef.lean:15–31` conditions on `Runs`. Timing alone therefore gives no termination guarantee. Memory objects exclude compiler spills. Seed-derived values may remain. |
| Further calls, methods and layouts | `README.md:206` and `SOUNDNESS.md:171–209,298–315` cover multiplication, point checks and decompression, groups of eight, stored multiples, individual and batch verdicts, ten ECDH methods and alternative layouts, each to different depths. Assembly for extra calls excludes P-521 mulx. Contracts remain premises in translated Rust for extra calls, x86 methods and layouts. C has limited digests, counts and offsets. AArch64 has separate method proofs and IFMA separate layout proofs. `NistP.Small.Extra.checks_all` requires two lookup equalities, `0 < s ∧ s < 100` and `Parts`. That structure requires size, single-claim and group behavior. `ChecksAll` adds length below `2^50`, row, listing, storage and stage conditions. See `N/Small/Extra/Loops.lean:55–71,188–190`. The C batch call as a whole is tested. Lines 191 and 610 of SOUNDNESS explicitly flag the remaining premise. |
| Go | `README.md:204` and `SOUNDNESS.md:211–232,317–333` cover eleven Linux configurations, FIPS and BoringCrypto off, most exports, up to three key draws, digests at most 128 bytes and verification up to a standard-library fallback. The model uses a first RFC 6979 candidate. The installed `AroundSecrets` hook is assumed value-preserving. With the default absent hook, the specific proof coverage is `pin` and `unpin`. `NistP.GoSmall.Trace.P521Wide.wholeSign` and `wholeVerify` at `N/GoSmall/Trace/Files/P521Wide/WholeSign.lean:11` and `N/GoSmall/Trace/Files/P521Wide/WholeVerify.lean:9` instantiate `SignsDigests` and `Checks`. The definitions at `N/GoSmall/Trace/Says.lean:129–142` quantify over specified input memory and 32 random bytes for signing, and require a nonempty digest for success. `NistP.GoSmall.Seam.P521Wide.onMemory`, `N/GoSmall/Seam/All.lean:67–68`, joins results on memory. The layer-by-layer timing link is trusted. Workspace, allocation, DIT and pin claims have the exclusions listed at lines 229–232 and 319–333. |

### What is empirical

The authors report back-to-back speedups of 3.4–5.3× over AWS-LC for C ECDH on five IFMA cores, 1.7–3.4× on six other cores, and 1.3–3.7× versus Verified Garbage across four operations on twelve cores. The measurements include separate baselines for Go, ablations of trees, recoding, tangent and plane methods, and a roughly three-to-fivefold repeated-verification gain with stored tables. See `README.md:14,155–187`. The timing detection limits, divstep savings, clock model, pacing tradeoff, special-load, multiplication and prefetch observations and mitigations at `README.md:25,39–42,216–230` are measurements or engineering guidance. The authors report residual differences including unexplained ones. They do not claim universal hardware independence. I did not rerun or independently substantiate any performance ratio, detection threshold, hardware effect, advisory or novelty claim.

## 3. Assumptions, disclosure and vacuity

The following assumptions are explicitly documented. “Disclosed” records whether the note describes the limitation, without judging intent.

| SOUNDNESS lines | What must be trusted or supplied |
|---|---|
| A1, 339–346 | Loaded readable code and tables, argument and alias discipline, stack size and alignment, control-register and feature bits, real CPU support and enabled protections. |
| A2, 348–350 | Single-threaded modeled execution without faults, self-modification, signals or speculation. The stronger x86 contract varies some of these conditions. |
| A3, 352–374 | The mapping from equal traces to equal time is approximate. It depends on observer choices for load forms, masks, operands, MXCSR and DIT. Evidence for certain instruction forms is incomplete. |
| A4, 376–378 | Integrity of curve structures, programs, stored multiples, constants and tables. Stored peer tables also require confidentiality per `README.md:228`. |
| A5, 380–388 | Suitable digests and nonces, fresh independent scale seeds, uniform independent hidden 16-byte strings per fixed claim, Go random source, SHA-2, point handling and fallback behavior. |
| A6, 390–392 | 64-bit little-endian targets and enough memory for locals. |
| T1–T3, 398–414 | Lean and Mathlib, limited compiled evaluation, correspondence of statements and specifications to intended inputs and standards. The digest premise is explicitly mentioned. |
| T4–T6, 416–450 | Processor and patched Sail models, translation and state relations, scripts, instruction parsers, assembler and linker, hash comparison and SVE treatment above 128 bits. |
| T7, 452–486 | Trusted semantics and readers for C, LLVM IR and Go. Address layout, defaults for unwritten bytes, alias metadata, lifetimes, Go frontend/printers and the connection to source remain assumptions or controls. |
| T8–T9, 488–521 | Fuel and opacity. Some parsers stop or refuse at limits. Some checks reject on budget exhaustion. The 400-turn lattice model checks its result and can fall back. The Go branch depth has evidence, three draws remain a real limit. The recursion scan has exclusions. Opaque search and foreign symbols are treated separately below. |
| T10–T11, 523–553 | Compiler, runtime, dump and driver fidelity, stubs, call layouts, assembly stand-ins, the meaning of declassified outputs, barriers and residual-data observations. |
| T12–T13, 555–576 | Go name/layout correspondence, timing table, pool and selected library stand-ins. Rust extraction and translation, library models, legal layouts and a single foreign-call function for identical arguments. |

**Non-vacuity checks.** I locally compiled `NistP.Shell.P384.zeros_refused` and its P-521 counterpart at `N/Cores/Common/Witness.lean:29,65` and `NistP.Small.Routine.P384.zeros_fail` and its counterpart at `N/Small/Routine/Refuted.lean:10,32`. They rule out constant zero implementations for the named specifications. `NistP.GoSmall.Asm.Refused.refused_all` at `N/GoSmall/Asm/Refused.lean:129–137` includes `Loaded env prog` and rejects the fifteen synthetic cases. These are evidence that the specifications distinguish some wrong behavior.

`SOUNDNESS.md:592–626` supplies a witness inventory. For example `N/Small/Aeneas/Join/Any.lean:42–52,68` includes joint witnesses for the translation’s loaded-text and foreign-call premises. Some model lists have no accepted instance shown (line 62). For some wrappers the second compared run has no termination proof (lines 549–550). Selected further calls, methods and layout premises have no witness (line 610). A missing witness leaves satisfiability open. I did not prove any such premise impossible. The timing fault-control timeout convention is separately disclosed at line 626.

## 4. Axioms and build evidence

- `proofs/THEOREMS.md:5–7` reports 94,010 main modules, 2,177,404 lines, 37,543 standard-only headlines and five compiler-assisted headlines. The source count reproduces those totals after applying the index’s `/test/` exclusion. I inspected 4,823 loose Lean files plus 89,284 members in 30 archives, **94,107 files total**. Of these 97 are outside the main count, including translation, tooling, controls and the separate Sail project. The separate certificate archive had no Lean files.
- No `sorry` or `admit` proof and no explicit main-tree `axiom` declaration surfaced. The raw `admit` is an English verb at `N/Small/Extra/Far.lean:21`. `sorryAx` is named by auditors at `proofs/tools-machine/Audit.lean:118–119` and `proofs/tools-machine/second/Replay.lean:18–19`. **Five explicit axiom declarations do exist** at `proofs/tools-eval/Trees.lean:4–8`, inputs for evaluation controls outside the main tree, `proofs/tools-eval/README.md:3,20`. I found no evidence that they discharge a headline theorem.
- The filtered scan records 38 `native_decide` occurrences in 19 files and no literal `bv_decide` use in Lean code. The 60 original `#print axioms` commands occur at `N/Small/Seam/All.lean:17–76` in `proofs/generated/Small-Seam.tar.xz`. These counts concern syntax. `N/Machine/Compiled.lean:1–3` supplies a compiled tactic rule and `N/Kernel/Cert.lean:1–16` explains kernel replay of split checks. The computed dependency sets carry more evidence than keyword counts.
- The compiler-dependent names are `NistP.Inversion.halfDelta_384_zero_exact`, `halfDelta_384_unit_exact` and `halfDelta_384_least` in that namespace (`N/Inversion/CountExact384.lean:26,32,42`), `NistP.Models.Vartime.Witnesses384.decided` (`N/Models/Vartime/P384Witnesses.lean:56–58,124`), and `NistP.Edge.Time.Leaks.all` (`N/Edge/Time/Leaks.lean:54–81`). Compare `proofs/theorems/Inversion.md:29–31`, `proofs/theorems/Models.md:264` and `proofs/theorems/Edge.md:34`. **Only the last of those five was locally queried.** Its extra axiom appears at `axioms.log:65–68`. It is a negative control on sample C bodies. `SOUNDNESS.md:402–408` accounts for all five and additional non-headline uses.
- The main scan includes 111 `partial`, 20 `opaque`, 224 `unsafe` and seven `implemented_by` tokens. The remaining files include 26 `partial` and 39 `opaque` tokens. These include names and metaprograms. For example `proofs/Fastp/FunsExternal.lean:45` defines `arch.opaque` as an identity in the result monad. Lines 49 and 64–71 contain six actual opaque declarations. `proofs/BASIS.txt:34–51` identifies three statements over project searches using `egcd`, `reduce` and `expansions`, at `N/Arith/NetFind.lean:6` and `N/Arith/SlpEquivFind.lean:32,55`. Opaqueness gives no theorem about the hidden algorithm. The partial-search and Rust exceptions are disclosed in T9.
- `proofs/REPLAY.txt:1–12` reports complete leanchecker coverage, 88,047/88,052 C and Rust and 3,247/3,307 Go modules in lean4lean and nanoda, and no con-leche run in this record. Compiled evaluations remain axioms under those replays. `SOUNDNESS.md:681–696` qualifies what each audit and replay checks.

### Commands and observed output

I copied `proofs/` and the relevant neighboring note 000014 and 000015 directories under `results/build/`, preserving their relative layout. I ran the following in the proof copy. [lake.log](lake.log) and [unpack.log](unpack.log) contain the exact output.

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ lake build NistP.Formulas.Doubling.DblTangent4m3s
error: aeneas: package directory not found: <audit_root>/megaswarm_wave2_applied/000002-fast-p521-p384/results/build/000002-fast-p521-p384/proofs/.lake/packages/aeneas
exit=1
$ python3 tools-machine/modules.py unpack
exit=0
$ python3 tools-machine/modules.py check
exit=0
```

Lake’s failure occurred in dependency resolution. `proofs/lakefile.toml:7–26` requires Aeneas even for this invocation. I found a read-only Mathlib cache at the exact pinned Git revision `d13f23b723b8a846827a245b89c10fc7d3f11612` ([caches.log](caches.log)). [direct.py](direct.py) uses that cache and the installed pinned Lean directly on the copied files. It follows selected imports and writes local objects under `results/oleans/`. This trusts the cached library objects. I did not independently rebuild Mathlib. A first pass omitted the `Forms` import prefix. I corrected the driver and the four outstanding standards targets completed ([initial log](more.log), [retry](standards.log)). `checks.log:13–14` contains an exponentiation threshold warning for `N/Arith/DoubleTheory.lean:226` with exit 0.

[Reproduction commands](reproduce.sh) list the selected roots and reuse existing objects. The compilation logs [direct](direct.log), [extra](extra.log), [layouts](layouts.log), [checks](checks.log), [controls](controls.log) and the two standards logs include the actual `lean -j2 -s131072 -Dlinter.all=false -DElab.async=false -DmaxHeartbeats=4000000 -o …` invocations. The build groups overlap. [annex.log](annex.log) reconciles successful commands with distinct objects.

```text
logged success 482 objects 482 difference set()
module groups Counter({'NistP': 386, 'Standards': 46, 'Theorems': 26, 'Isa': 21, 'Forms': 3})
paired formulas 659
non-point syntactic candidates 5
exact lists 39 empty lists 34
schedule files 39
```

[Queries.lean](Queries.lean) and [query.log](query.log) give 767 successful queries. Twelve declarations had no axioms, 48 used only `propext`, 30 used `propext` and `Quot.sound`, 676 used all three standard axioms, and one used those plus the compiled axiom. Selected output follows.

```text
'NistP.Arith.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
'NistP.Edge.Time.Leaks.all' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 NistP.Edge.Time.Leaks.all._native.native_decide.ax_1]
'NistP.Formulas.dbl_tangent_4m3s.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'NistP.Sched.exact_on_code' depends on axioms: [propext]
'NistP.P521' depends on axioms: [propext, Classical.choice, Quot.sound]
exit=0
```

The full project is much larger. `SOUNDNESS.md:657–679` estimates roughly 10,000 processor hours for the C and Rust build and about 2 TB for the full run. `check.sh quick` explicitly skips Lean (`check.sh:2`). I did not substitute a quick test for a complete build. The local results above establish the checked subset only. [Final validation](verification.log) checks the source locations, signature excerpts and run logs.

