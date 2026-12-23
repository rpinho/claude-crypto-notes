# Ten claims about the cryptography notes

**Two central claims hold, seven are partly right and one is overstated or false.** Nine underlying limitations are explicitly disclosed. The empirical study earns partial disclosure. None of the ten central limitations is wholly undisclosed.

The strongest criticism is about what readers can infer from a proof label. The clearest error in the critique is FAEST′, where a premise from one proof route is presented as the whole result. The clearest engineering warning comes from the authors’ own M2 and Zen 5 measurements.

## Scorecard

| # | Notes | nadim_factually_right | anthropic_disclosed_it | Decisive point |
|---|---|---|---|---|
| 1 | 000007 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | Real runtime gap. The comparison uses selected upper bounds and estimates. |
| 2 | 000005 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | One modeled password threshold becomes a universal login limit in the headline. |
| 3 | 000006 | OVERSTATED_OR_FALSE | EXPLICITLY_DISCLOSED | The post generalizes one open assumption across separate theorems. |
| 4 | 000003 / 000015 | TRUE | EXPLICITLY_DISCLOSED | Both signals are documented. The measurements do not demonstrate key recovery. |
| 5 | 000014 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | The count checks out. The estimate includes optional and non-normative items. |
| 6 | 000090 | PARTIALLY_TRUE | PARTIALLY_DISCLOSED | Hindsight is credible. The proof also checks sensitivity and repeated entries. |
| 7 | 000018 | TRUE | EXPLICITLY_DISCLOSED | The function is absent by design. The theorem is conditional existence. |
| 8 | 000040 / 000041 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | The sizes are real. The post mixes sampling models and overstates a conjecture. |
| 9 | 000025 / 000028 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | Real model differences. The post confuses memory and program text in 000025. |
| 10 | 000088 | PARTIALLY_TRUE | EXPLICITLY_DISCLOSED | The circuit gap is real. The 512× figure compares unlike units. |

## Reading the evidence

The [saved Symbolic Software post](../kaepora_blog.txt#L57) is the claim source. Citations use one-based line numbers relative to this folder’s parent. The local notes checkout is at `a9d52cd52f439085d5bcb306a8c318cd258878e9`.

The unit of judgment is one numbered section of the saved post. TRUE means the central factual assertion holds in context. PARTIALLY_TRUE means a material fact survives alongside a consequential overstatement. OVERSTATED_OR_FALSE means the central allegation fails even if supporting details are accurate. Opinions about motives and the ranking of the ten are outside the score.

Disclosure concerns the underlying limitation, even when the post draws an unsupported inference. EXPLICITLY_DISCLOSED requires a direct statement in a README or SOUNDNESS file, including the Lean guide. PARTIALLY_DISCLOSED means a material part requires another source. UNDISCLOSED_OR_MISLEADING means the documentation omits or contradicts the central limitation. Prominence is discussed separately.

I compared the supplied files, formal statements and prior audit results. I independently recounted the two datasets. I did not rebuild Lean, rerun hardware tests, verify external cryptanalytic estimates or evaluate attacks. Numbers from those sources are reported model results. Text in code spans is verbatim, sometimes a substring of a longer line.

The saved post names documents and datasets but gives no .lean, .rs or .c filenames or line numbers. I selected the source excerpts independently. Six notes have SOUNDNESS.md and prior note-specific audits. For 000018, 000025, 000028, 000040, 000041, 000088 and 000090, I used the main and Lean READMEs. Neither requested audit directory has a dedicated review for those seven.

## 1. ML-DSA and the cost of a reduction

**000007** · [Post, lines 57–75](../kaepora_blog.txt#L57)

**PARTIALLY_TRUE**  
The missing total runtime theorem is real. The post accurately transcribes several rows at 2⁶⁴ queries and calls. It turns upper bounds on particular simulations into a general speed comparison with breaking a signature. A ceiling on cost cannot establish a minimum runtime. The comparison uses estimates for underlying problems, with different units and oracle choices. The erased-run example exceeds one under the stated proportional interpretation for 1,024 keys at level 44 using the proved ceiling. The measured figure is smaller. Neither comparison times a forgery.

**EXPLICITLY_DISCLOSED**  
The README gives the extra-oracle interpretation, norm change and work caveat. SOUNDNESS separately excludes generated C unforgeability and zeroization, and distinguishes tested call composition from step-level Sail results. The paper does cite Kobeissi.

### Evidence for the factual ruling

- [`repo/notes/000007-verified-ml-dsa/writeup/1-intro.tex:38`](../repo/notes/000007-verified-ml-dsa/writeup/1-intro.tex#L38)  
  `` Kobeissi~\cite{Kob26} examines the limits of verified libraries. ``
- [`repo/notes/000007-verified-ml-dsa/writeup/refs.tex:61`](../repo/notes/000007-verified-ml-dsa/writeup/refs.tex#L61)  
  `` N.~Kobeissi. {Verification Theatre: False Assurance in Formally Verified Cryptographic Libraries} ``
- [`repo/notes/000007-verified-ml-dsa/lean/common/Solution.lean:44`](../repo/notes/000007-verified-ml-dsa/lean/common/Solution.lean#L44)  
  `` theorem unforgeableC : Claim.unforgeableC ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:147`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L147)  
  `` The table places the larger costs, at 2^64 queries and calls, next to the core-SVP estimates. ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:152`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L152)  
  `` | polynomials of `sampledQ` | quantum, rational amplitudes | up to 2^165 field multiplications (2^167 at ML-DSA-87) for one polynomial, quadratic in q̂ | above the quantum estimate for MLWE at ML-DSA-44, equal to it at -65, above those for MSIS at both; the quantum bounds there are read relative to a further random oracle | ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:153`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L153)  
  `` | scans of the programmed points | quantum, without QRACM | 2^130 to 2^138 comparisons | above every estimate at ML-DSA-44 | ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:155`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L155)  
  `` | shuffle, with every query superposed, as `oneOracleQ` and `leakyOneOracleQ` allow | shuffle form | 2^119.5 gates for the list at ML-DSA-44 | above the quantum estimate 2^112 | ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:151`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L151)  
  `` | erased runs | all for the binaries | 2^90 units of work as measured, 2^103 by `erasedCost` under its condition | in the proportional reading the quantum bound on 2^10 keys at ML-DSA-44 exceeds 1 for 2^103 units | ``

### Disclosure in the notes

- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:137`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L137)  
  `` No theorem bounds the total running time. ``
- [`repo/notes/000007-verified-ml-dsa/README.md:169`](../repo/notes/000007-verified-ml-dsa/README.md#L169)  
  `` the quantum bound there is read relative to a further random oracle that supplies them. ``
- [`repo/notes/000007-verified-ml-dsa/README.md:59`](../repo/notes/000007-verified-ml-dsa/README.md#L59)  
  `` for MSIS in ML-DSA-44 ours is 17% above their 380,930 ``
- [`repo/notes/000007-verified-ml-dsa/README.md:51`](../repo/notes/000007-verified-ml-dsa/README.md#L51)  
  `` | norm bound for MSIS | 445,441 | 1,048,184 | 1,048,336 | ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:184`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L184)  
  `` Unforgeability and zeroization are not claimed for the generated C. ``
- [`repo/notes/000007-verified-ml-dsa/SOUNDNESS.md:5`](../repo/notes/000007-verified-ml-dsa/SOUNDNESS.md#L5)  
  `` Our definition of a call on the model, however, is only tested, and no theorem composes such calls with runs of Sail. ``

### Prior audit

The prior audit reports 372 validated exports and a separate digest discrepancy in archived check records. Checking those propositions does not supply a total runtime theorem.

- [`megaswarm/000007-verified-ml-dsa/results/final_verdict.json:5`](../megaswarm/000007-verified-ml-dsa/results/final_verdict.json#L5)  
  `` All 372 exported statements passed validation using only standard Lean axioms. ``
- [`megaswarm/000007-verified-ml-dsa/results/final_verdict.json:8`](../megaswarm/000007-verified-ml-dsa/results/final_verdict.json#L8)  
  `` Both stored check-one.txt and check-full.txt records contain a source digest that fails the repository's own comparison against the audited revision. ``

## 2. Sylvanite and 80,700 logins

**000005** · [Post, lines 76–92](../kaepora_blog.txt#L76)

**PARTIALLY_TRUE**  
2^16.3 is about 80,700. It is a derived threshold for one password bound in the quantum random-oracle model (QROM), with one key, relayed honest sessions, 2¹²⁸ units of adversary work and a 20-bit guessing baseline. The chosen cutoff doubles that baseline. It does not put success at 100% or expire every theorem. The hash and session columns are separate scenarios. The pseudorandomness cutoff is different again. The note treats verifiability separately. The 62.5 kB figure belongs to V192. The seed warning is about reusing a seed, while the API provides labeled derivation from a master.

**EXPLICITLY_DISCLOSED**  
The table, adversary budget, limited Category 3 claim and accumulated verification error are prominent. The documentation distinguishes script calculations from proved formulas. A request retirement policy and this illustrative session threshold answer different questions.

### Evidence for the factual ruling

- [`repo/notes/000005-pq-voprf/lean/Challenge/Qrom.lean:79`](../repo/notes/000005-pq-voprf/lean/Challenge/Qrom.lean#L79)  
  `` n.eval ≤ e → n.aim q ≤ a → Calls A (Pw.wLoose g p) 0 → n.work + 2 ^ 11 * n.session ≤ V → ``
- [`repo/notes/000005-pq-voprf/README.md:136`](../repo/notes/000005-pq-voprf/README.md#L136)  
  `` | QROM bound | hash queries | sessions | hash queries, with own work | sessions, with own work | ``
- [`repo/notes/000005-pq-voprf/README.md:138`](../repo/notes/000005-pq-voprf/README.md#L138)  
  `` | pseudorandomness | $2^{ 43.6 }$ | $2^{ 32.8 }$ | $2^{ 28.9 }$ | $2^{ 26.5 }$ | ``
- [`repo/notes/000005-pq-voprf/README.md:139`](../repo/notes/000005-pq-voprf/README.md#L139)  
  `` | passwords | $2^{ 37.9 }$ | $2^{ 27.6 }$ | $2^{ 18.6 }$ | $2^{ 16.3 }$ | ``
- [`repo/notes/000005-pq-voprf/SOUNDNESS.md:248`](../repo/notes/000005-pq-voprf/SOUNDNESS.md#L248)  
  `` Alongside 2^128 units, for both scans and trees, the bound on pseudorandomness becomes vacuous after 2^28.9 hash queries or 2^26.5 relayed sessions, and the bound on passwords after 2^18.6 or 2^16.3. ``
- [`repo/notes/000005-pq-voprf/README.md:92`](../repo/notes/000005-pq-voprf/README.md#L92)  
  `` | V192 | 62.5 kB | 415 kB | 30.1 ms | 4.01 ms | ``
- [`repo/notes/000005-pq-voprf/code/sylvanite/src/api.rs:117`](../repo/notes/000005-pq-voprf/code/sylvanite/src/api.rs#L117)  
  `` pub fn derive_seed<S: Suite>(master: &[u8], label: &[u8]) -> Result<Box<Zeroizing<[u8; DIGEST_BYTES]>>, Error> { ``
- [`repo/notes/000005-pq-voprf/writeup/USE.md:77`](../repo/notes/000005-pq-voprf/writeup/USE.md#L77)  
  `` Two different public keys derived from one seed can reveal the secret key. ``

### Disclosure in the notes

- [`repo/notes/000005-pq-voprf/README.md:134`](../repo/notes/000005-pq-voprf/README.md#L134)  
  `` With the estimated costs inserted they end well inside the lifetime of a key, although we know of no matching attack ``
- [`repo/notes/000005-pq-voprf/README.md:134`](../repo/notes/000005-pq-voprf/README.md#L134)  
  `` They are for one key and for calls of a single kind, whether hash queries or honest sessions that the adversary relays. ``
- [`repo/notes/000005-pq-voprf/SOUNDNESS.md:134`](../repo/notes/000005-pq-voprf/SOUNDNESS.md#L134)  
  `` A bound *becomes vacuous* at the count of calls where it reaches 1 or, for passwords, twice the trivial probability p_G = 2^-20. A script (writeup/facts.py) computes these counts from the formulas of the bounds as Lean exports them; they are not theorems unless one is named. The conventions follow. ``
- [`repo/notes/000005-pq-voprf/README.md:132`](../repo/notes/000005-pq-voprf/README.md#L132)  
  `` No other property is claimed at this level, and the proved bounds alone do not establish it. ``
- [`repo/notes/000005-pq-voprf/README.md:7`](../repo/notes/000005-pq-voprf/README.md#L7)  
  `` An incorrect response gets past them with probability $2^{-39}$ on each attempt, a probability that accumulates over all clients. ``
- [`repo/notes/000005-pq-voprf/README.md:128`](../repo/notes/000005-pq-voprf/README.md#L128)  
  `` The application must retire a key after $2^{ 55 }$ to $2^{ 63 }$ requests, depending on the suite ``
- [`repo/notes/000005-pq-voprf/SOUNDNESS.md:138`](../repo/notes/000005-pq-voprf/SOUNDNESS.md#L138)  
  `` For uniform 20-bit passwords, the rows for the OPRF allow no guess but the final one. ``
- [`repo/notes/000005-pq-voprf/README.md:128`](../repo/notes/000005-pq-voprf/README.md#L128)  
  `` The power-residue PRF with a public prime has no known reduction to a standard problem ``
- [`repo/notes/000005-pq-voprf/SOUNDNESS.md:18`](../repo/notes/000005-pq-voprf/SOUNDNESS.md#L18)  
  `` a deployment must count rejected responses over all clients. ``

### Prior audit

The prior audit matched the statements to declarations. Its independent build was incomplete and it flagged digest mismatches. Neither finding validates a universal login limit.

- [`megaswarm_wave2_applied/000005-pq-voprf/results/final_verdict.json:5`](../megaswarm_wave2_applied/000005-pq-voprf/results/final_verdict.json#L5)  
  `` Independent Lean verification covered 17 modules and 442 declarations, but none of the 22 headline claims was independently checked end to end. ``
- [`megaswarm_wave2_applied/000005-pq-voprf/results/final_verdict.json:8`](../megaswarm_wave2_applied/000005-pq-voprf/results/final_verdict.json#L8)  
  `` Both published Lean PASS records fail the repository's explicit source-digest validation against the audited release. ``

## 3. FAEST′ and the seven fixed hashes

**000006** · [Post, lines 93–106](../kaepora_blog.txt#L93)

**OVERSTATED_OR_FALSE**  
The categorical sentence “They never prove it is unforgeable” fails. Separate classical and quantum theorems cover FAEST′ with presignatures under random-oracle and AES assumptions. The seven-fixed-hash premise belongs to a particular route from the three-party protocol to ordinary unforgeability. The real limitation is composition across models. The package leaves that premise open. The deterministic and mixed-use query numbers describe particular bounds, and the adaptive examples concern a sum of bounds. They are not observed failure rates.

**EXPLICITLY_DISCLOSED**  
The note identifies both endpoints, the missing composition, fault sensitivity and the Even–Mansour caveat. It states the free resources in the quantum estimates. A reader can reasonably want the composition limit nearer the headline.

### Evidence for the factual ruling

- [`kaepora_blog.txt:95`](../kaepora_blog.txt#L95)  
  `` They never prove it is unforgeable. ``
- [`repo/notes/000006-faest/lean/Potluck/Single/Closed.lean:156`](../repo/notes/000006-faest/lean/Potluck/Single/Closed.lean#L156)  
  `` theorem preUnforgeableClosed : PreUnforgeableClosed := by ``
- [`repo/notes/000006-faest/lean/Potluck/Quantum/Main.lean:178`](../repo/notes/000006-faest/lean/Potluck/Quantum/Main.lean#L178)  
  `` theorem qPrePaperForm : QPrePaperForm := fun s T b strong hT hW A q qp hA hp ε ht hj => by ``
- [`repo/notes/000006-faest/SOUNDNESS.md:63`](../repo/notes/000006-faest/SOUNDNESS.md#L63)  
  `` | FAEST′ with presignatures is strongly unforgeable, at the classical levels of v3 | proved; the levels given the values | ROM; A0, A2\*, A4, and A3 for EM; the same check of length; the ICM values assumed for AES | `PreUnforgeableClosed`, `PreConcrete` | ``
- [`repo/notes/000006-faest/SOUNDNESS.md:64`](../repo/notes/000006-faest/SOUNDNESS.md#L64)  
  `` | It is strongly unforgeable for quantum forgers, at the lower levels below, for a key used only through presignatures | proved | QROM; A1, A4, A3 for EM, and single-key security or, for forgers with unitary gates, A2\* without multiplicative slack ($\eta=0$) | `QPrePaperForm`, `Tight.Unforgeable` | ``
- [`repo/notes/000006-faest/SOUNDNESS.md:117`](../repo/notes/000006-faest/SOUNDNESS.md#L117)  
  `` | Three parties, down to ordinary unforgeability of FAEST′ | proved | the four 128-bit sets; classical, static; four hashes random and seven fixed; A7 to A9, the PRF of A6, single-key security with a loss of $112N$ for $N\le2^{32}$ signatures and $2^{80}$ queries | `Rep3.E2E.FromOrdinary`, `FromOrdinaryNumbers` | ``
- [`repo/notes/000006-faest/README.md:172`](../repo/notes/000006-faest/README.md#L172)  
  `` | FAEST′, deterministic | $2^{26}$ | `QSignNumbers` | ``
- [`repo/notes/000006-faest/README.md:184`](../repo/notes/000006-faest/README.md#L184)  
  `` A single deterministic signature under the same key cuts the presignature row to $2^{25}$ (`Tight.SignNumbers`). ``
- [`repo/notes/000006-faest/README.md:176`](../repo/notes/000006-faest/README.md#L176)  
  `` The figures are heuristic, since they treat generic attacks as optimal, and they depend on how work is counted. ``

### Disclosure in the notes

- [`repo/notes/000006-faest/SOUNDNESS.md:122`](../repo/notes/000006-faest/SOUNDNESS.md#L122)  
  `` FAEST′ is assumed to be unforgeable with seven fixed hashes. No theorem discharges that assumption or gives it a value. ``
- [`repo/notes/000006-faest/SOUNDNESS.md:153`](../repo/notes/000006-faest/SOUNDNESS.md#L153)  
  `` No theorem composes steps 1 and 2, since one fixes the hash while the other idealises it. ``
- [`repo/notes/000006-faest/README.md:9`](../repo/notes/000006-faest/README.md#L9)  
  `` FAEST′ is more vulnerable to faults than FAEST ``
- [`repo/notes/000006-faest/README.md:69`](../repo/notes/000006-faest/README.md#L69)  
  `` For the Even–Mansour variant, however, our proof assumes such attacks away. ``
- [`repo/notes/000006-faest/README.md:179`](../repo/notes/000006-faest/README.md#L179)  
  `` They are given quantum-accessible memory, their own random oracles and runs of the prover at no charge. ``
- [`repo/notes/000006-faest/SOUNDNESS.md:120`](../repo/notes/000006-faest/SOUNDNESS.md#L120)  
  `` at 12-of-23 or 7-of-32 for quantum forgers, with dealt double sharings. ``
- [`repo/notes/000006-faest/README.md:184`](../repo/notes/000006-faest/README.md#L184)  
  `` counting classical work as quantum leaves no bound. ``

### Prior audit

The previous audit checked the 519 core propositions. It separately flagged a combined-call limit in the mixed table. That caveat does not erase the single-signer theorems.

- [`megaswarm/000006-faest/results/final_verdict.json:5`](../megaswarm/000006-faest/results/final_verdict.json#L5)  
  `` "what_is_actually_proven": "All 519 advertised core propositions typechecked, establishing conditional security bounds and correctness results in specified formal models. The separate Rust correspondence project was inspected but could not be built.", ``
- [`megaswarm/000006-faest/results/final_verdict.json:8`](../megaswarm/000006-faest/results/final_verdict.json#L8)  
  `` "The mixed quantum security table implies additive allowances of 2^64 presignatures and 2^28 ordinary signatures (2^27 for the ideal-value variant), whereas the Lean theorems require at most 2^64 combined calls." ``

## 4. M2 prefetching and Zen 5 timing

**000003 / 000015** · [Post, lines 107–120](../kaepora_blog.txt#L107)

**TRUE**  
The two reported effects and the compiler boundary check out. The M2 percentages compare two input classes for each key format. The table also has a separate control. Zen 5 shows a difference on the constant-rate clock that disappears in core cycles. Frequency is a proposed explanation. Neither test establishes key recovery or contradicts a theorem about a specified observer. The post correctly qualifies the fmov omission as a feature of the standard observer. Applying that omission to 000003 would be wrong because its observer adds fmov.

**EXPLICITLY_DISCLOSED**  
000003 prints the observations and M2 mitigation status in the main README. It distinguishes the assembly bytes from compiled C. In 000015 the link from events to elapsed time is assumption A4. The proof against Sail has a separate scope.

### Evidence for the factual ruling

- [`repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md:7`](../repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md#L7)  
  `` | core | call | class 1 | class 0 | ``
- [`repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md:9`](../repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md#L9)  
  `` | M2 | precomputed key | 25% | 0.2% | ``
- [`repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md:10`](../repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md#L10)  
  `` | | encoded key | 26% | 0.9% | ``
- [`repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md:11`](../repo/notes/000003-fast-mlkem-mldsa/bench/dmp/README.md#L11)  
  `` | | control, DIT on | 22% | 0.05% | ``
- [`repo/notes/000003-fast-mlkem-mldsa/bench/dmp/library.c:17`](../repo/notes/000003-fast-mlkem-mldsa/bench/dmp/library.c#L17)  
  `` void open_with(int prepared, const uint8_t *ct, uint8_t *out) { ``
- [`repo/notes/000003-fast-mlkem-mldsa/bench/ct/README.md:82`](../repo/notes/000003-fast-mlkem-mldsa/bench/ct/README.md#L82)  
  `` The three operations that do not pass above pass in core cycles with all classes ``
- [`repo/notes/000015-processor-model/lean/Isa/Instr.lean:69`](../repo/notes/000015-processor-model/lean/Isa/Instr.lean#L69)  
  `` def Observer.standard : Observer := [.reload, .prefetch, .bitMask, .accessMask, .predicate, .vectorMul, .stringStore, .division, .urshr, .dot] ``
- [`repo/notes/000003-fast-mlkem-mldsa/lean/TCB/Observer.lean:7`](../repo/notes/000003-fast-mlkem-mldsa/lean/TCB/Observer.lean#L7)  
  `` def observer : Observer := .fmov :: Observer.standard ``

### Disclosure in the notes

- [`repo/notes/000003-fast-mlkem-mldsa/README.md:155`](../repo/notes/000003-fast-mlkem-mldsa/README.md#L155)  
  `` | Apple M1, M2 | DIT does not turn off the data-dependent prefetcher of [GoFetch](https://gofetch.fail); on M2 it [acts on the decrypted ML-KEM message](bench/dmp/README.md) | none in this code; on M4, [DIT stops it](code/README.md#processor-modes) | ``
- [`repo/notes/000003-fast-mlkem-mldsa/README.md:151`](../repo/notes/000003-fast-mlkem-mldsa/README.md#L151)  
  `` On Zen 5, signing on constant or sparse keys runs up to 4 cycles faster when timed by a constant-rate clock but not in core cycles, which points to the clock frequency. ``
- [`repo/notes/000003-fast-mlkem-mldsa/SOUNDNESS.md:5`](../repo/notes/000003-fast-mlkem-mldsa/SOUNDNESS.md#L5)  
  `` The machine code compiled from the C, including what it leaves on the stack, is tested but not proved ``
- [`repo/notes/000015-processor-model/SOUNDNESS.md:21`](../repo/notes/000015-processor-model/SOUNDNESS.md#L21)  
  `` The time of a run depends only on its events for the named observer. So there is no speculation and no prefetch that depends on data ``
- [`repo/notes/000015-processor-model/SOUNDNESS.md:13`](../repo/notes/000015-processor-model/SOUNDNESS.md#L13)  
  `` | Sail's model → processor | trusted (T1, A3) | ``
- [`repo/notes/000003-fast-mlkem-mldsa/README.md:15`](../repo/notes/000003-fast-mlkem-mldsa/README.md#L15)  
  `` Lean proofs treat the C and the assembly together, from the public functions down, under models of the language and of both architectures. ``

### Prior audit

The earlier check of 000003 was partial. The 000015 review checked the Isa claims and found separate contract issues. Neither review substitutes for reproducing the hardware measurements.

- [`megaswarm_wave2_applied/000003-fast-mlkem-mldsa/results/final_verdict.json:5`](../megaswarm_wave2_applied/000003-fast-mlkem-mldsa/results/final_verdict.json#L5)  
  `` The remaining 46 exports, including all 27 target-specific results, were not independently verified. ``
- [`megaswarm_wave2_applied/000015-processor-model/results/final_verdict.json:5`](../megaswarm_wave2_applied/000015-processor-model/results/final_verdict.json#L5)  
  `` All 26 audited Isa claims checked with standard axioms, and all 152 Isa modules replayed successfully. ``
- [`megaswarm_wave2_applied/000015-processor-model/results/final_verdict.json:11`](../megaswarm_wave2_applied/000015-processor-model/results/final_verdict.json#L11)  
  `` two kernel-verified counterexamples expose narrower security guarantees than the documentation promises. ``

## 5. 88 documents and an estimate of residual omissions

**000014** · [Post, lines 121–137](../kaepora_blog.txt#L121)

**PARTIALLY_TRUE**  
I summed all 88 TSV rows. Defined plus stated gives 737 + 974 = 1,711. The five cited subtotals match, as do the two wrong values. The row test missed 41 of 84 removed conditions. The later clause readings together found 52 of a different set of 57. The range 80–170 concerns a mixed population including optional cases, constants and registries. Calling those all missing requirements overstates the evidence. Only the low estimate comes from list overlap. The high estimate uses planted items. I found a Standards import in each of the 13 downstream notes. An import alone cannot show that an omission affects its theorem.

**EXPLICITLY_DISCLOSED**  
SOUNDNESS spells out the units, sample sizes and estimators. The README says which part of X.690 it includes. An undocumented item in a clause table and an undisclosed risk of omissions are different claims.

### Evidence for the factual ruling

- [`repo/notes/000014-standards/results/clauses.tsv:5`](../repo/notes/000014-standards/results/clauses.tsv#L5)  
  `` document	listed first	listed second	in both	planted	planted found	present	refuted	defined	stated	wrong ``
- [`repo/notes/000014-standards/results/clauses.tsv:7`](../repo/notes/000014-standards/results/clauses.tsv#L7)  
  `` Fips186	54	59	44	2	2	9	3	16	30	0 ``
- [`repo/notes/000014-standards/results/clauses.tsv:12`](../repo/notes/000014-standards/results/clauses.tsv#L12)  
  `` Fips204	38	26	22	0	0	0	4	14	24	0 ``
- [`repo/notes/000014-standards/results/clauses.tsv:42`](../repo/notes/000014-standards/results/clauses.tsv#L42)  
  `` Rfc8439	9	9	7	0	0	0	0	4	6	1 ``
- [`repo/notes/000014-standards/results/clauses.tsv:54`](../repo/notes/000014-standards/results/clauses.tsv#L54)  
  `` Rfc9420	113	97	77	2	2	13	10	42	44	1 ``
- [`repo/notes/000014-standards/results/clauses.tsv:63`](../repo/notes/000014-standards/results/clauses.tsv#L63)  
  `` Rfc9846	103	168	119	2	2	2	11	108	31	0 ``
- [`repo/notes/000014-standards/results/clauses.tsv:69`](../repo/notes/000014-standards/results/clauses.tsv#L69)  
  `` Sec1	58	81	59	2	2	5	8	23	41	0 ``
- [`repo/notes/000014-standards/lean/Standards/Rfc9420.lean:746`](../repo/notes/000014-standards/lean/Standards/Rfc9420.lean#L746)  
  `` | _, parent root _ _ => ∀ P ∈ root, P.parent_hash = [] ``
- [`repo/notes/000014-standards/SOUNDNESS.md:109`](../repo/notes/000014-standards/SOUNDNESS.md#L109)  
  `` Two were wrong values, in a recommendation of RFC 8439 and in the parent hash at the root in RFC 9420. ``
- [`repo/notes/000014-standards/results/clauses.tsv:2`](../repo/notes/000014-standards/results/clauses.tsv#L2)  
  `` # Of 57 items taken out beforehand, the first reading found 49, the second 48, and one or the other 52. ``

### Disclosure in the notes

- [`repo/notes/000014-standards/README.md:9`](../repo/notes/000014-standards/README.md#L9)  
  `` It covers 88 documents: 31 publications of NIST, 55 RFCs (CFRG's among them), SEC 1 and the part of X.690 that keys need. ``
- [`repo/notes/000014-standards/SOUNDNESS.md:105`](../repo/notes/000014-standards/SOUNDNESS.md#L105)  
  `` | with a condition of the clause taken out | 84 | 43 of 84 | | ``
- [`repo/notes/000014-standards/SOUNDNESS.md:109`](../repo/notes/000014-standards/SOUNDNESS.md#L109)  
  `` Besides conditions on values, these readings count optional cases, constants, registries, alternative procedures, and preconditions wider or narrower than the text's. ``
- [`repo/notes/000014-standards/SOUNDNESS.md:111`](../repo/notes/000014-standards/SOUNDNESS.md#L111)  
  `` An estimated 80 to 170 such items are neither defined nor stated in a row. The lower figure is taken from the overlap of the two lists and undercounts where both readings miss alike; the higher is taken from the planted items. ``

<details>
<summary>One direct Lean import for each of the 13 downstream notes</summary>

- [`repo/notes/000001-threshold-ml-dsa/lean/Aggregate/Circuit/Proof/Encoding/Agree.lean:4`](../repo/notes/000001-threshold-ml-dsa/lean/Aggregate/Circuit/Proof/Encoding/Agree.lean#L4)  
  `` import Standards.Fips204.Lemmas.Hints ``
- [`repo/notes/000002-fast-p521-p384/proofs/NistP/Protocol/Standards/BitsThm.lean:3`](../repo/notes/000002-fast-p521-p384/proofs/NistP/Protocol/Standards/BitsThm.lean#L3)  
  `` import Standards.Fips186 ``
- [`repo/notes/000003-fast-mlkem-mldsa/lean/Spec/DsaApi.lean:1`](../repo/notes/000003-fast-mlkem-mldsa/lean/Spec/DsaApi.lean#L1)  
  `` import Standards.Fips204 ``
- [`repo/notes/000004-fast-frodokem/lean/Proof/Standards/AesTables.lean:2`](../repo/notes/000004-fast-frodokem/lean/Proof/Standards/AesTables.lean#L2)  
  `` import Standards.Fips197.Lemmas ``
- [`repo/notes/000005-pq-voprf/lean/Sylvanite/Spec/Fips202/Lanes.lean:1`](../repo/notes/000005-pq-voprf/lean/Sylvanite/Spec/Fips202/Lanes.lean#L1)  
  `` import Standards.Fips202 ``
- [`repo/notes/000006-faest/lean/Faest/Spec/AES.lean:1`](../repo/notes/000006-faest/lean/Faest/Spec/AES.lean#L1)  
  `` import Standards.Fips197 ``
- [`repo/notes/000007-verified-ml-dsa/lean/44/Fips/Set.lean:1`](../repo/notes/000007-verified-ml-dsa/lean/44/Fips/Set.lean#L1)  
  `` import Standards.Fips204 ``
- [`repo/notes/000008-threshold-mpc-in-the-head/lean/Test/KnownAnswers.lean:1`](../repo/notes/000008-threshold-mpc-in-the-head/lean/Test/KnownAnswers.lean#L1)  
  `` import Standards.Fips197.Fast ``
- [`repo/notes/000010-single-framework/lean/Frm/EvRfc.lean:3`](../repo/notes/000010-single-framework/lean/Frm/EvRfc.lean#L3)  
  `` import Standards.Field.Lemmas ``
- [`repo/notes/000011-bitcoin-upgrade/lean/Spec/Shrincs/Reference.lean:2`](../repo/notes/000011-bitcoin-upgrade/lean/Spec/Shrincs/Reference.lean#L2)  
  `` import Standards.Fips205 ``
- [`repo/notes/000012-pq-zcash/lean/quantum-proofs/sponge-collapsing-bound/Fips202.lean:2`](../repo/notes/000012-pq-zcash/lean/quantum-proofs/sponge-collapsing-bound/Fips202.lean#L2)  
  `` import Standards.Fips202.Lemmas ``
- [`repo/notes/000013-pq-vrf/lean/Vrf/Hash/Lms/Proof/Octets.lean:2`](../repo/notes/000013-pq-vrf/lean/Vrf/Hash/Lms/Proof/Octets.lean#L2)  
  `` import Standards.Basic.Lemmas ``
- [`repo/notes/000016-fast-hash-to-group-p384-p521/lean/Proof/Layout.lean:2`](../repo/notes/000016-fast-hash-to-group-p384-p521/lean/Proof/Layout.lean#L2)  
  `` import Standards.Sec1 ``

</details>

### Prior audit

The audit found a separate statement-lock coverage problem. Its ten missing theorem names cannot be added to this estimate.

- [`megaswarm_wave2_applied/000014-standards/results/final_verdict.json:8`](../megaswarm_wave2_applied/000014-standards/results/final_verdict.json#L8)  
  `` "Statement locks omit 10 named theorems across 14 clause references, allowing a demonstrated theorem-statement change to escape the advertised check.", ``

## 6. Hindsight and what Lean recounted

**000090** · [Post, lines 138–153](../kaepora_blog.txt#L138)

**PARTIALLY_TRUE**  
The data support serious hindsight concerns. I joined 603 records by ID. Both name fields are filled for 125/125 submissions and 419/478 proposals. At least one grader marked recall for 70/82 broken proposals, 5/7 dated to 2026 and 2/4 of those proposed in 2024–25. The individual 2026 counts are three and four. Neither grader alone claimed five. A filled name field cannot establish a correct identification. Self-reported recall cannot establish prior knowledge of an attack. The 18 generic submissions with a trapdoor or hint flag include five where one grader was unsure. Moving all 18 changes 37/65 versus 4/60 to 37/83 versus 4/42. Hindsight is plausible, but its causal contribution is unknown.

**PARTIALLY_DISCLOSED**  
The README acknowledges reputation, the reclassification and the five recall claims. The Lean guide disclaims validating the data. The outcome-aware writer of the submission descriptions and the widened 2026 window appear in the paper. That split earns partial disclosure. The 1,664 Lean lines include the records and checks for repeated entries, grading anomalies, a Shor sensitivity analysis and a robustness proof. “Just” two divisions is false.

### Evidence for the factual ruling

- [`repo/notes/000090-broken-pke-designs/tex/method.tex:5`](../repo/notes/000090-broken-pke-designs/tex/method.tex#L5)  
  `` The model, which knew the outcomes, was told to omit names, evaluations and any hint of later attacks. ``
- [`repo/notes/000090-broken-pke-designs/tex/method.tex:26`](../repo/notes/000090-broken-pke-designs/tex/method.tex#L26)  
  `` The test on 2026 was planned for attacks after June, a cutoff that would leave only one of the seven breaks, and we widened the test to the full year. ``
- [`repo/notes/000090-broken-pke-designs/code/designs.csv:16`](../repo/notes/000090-broken-pke-designs/code/designs.csv#L16)  
  `` nist2017-falcon,NIST 2017,2017,Falcon,2,none,,,,,,,,yes,, ``
- [`repo/notes/000090-broken-pke-designs/code/grades.csv:1`](../repo/notes/000090-broken-pke-designs/code/grades.csv#L1)  
  `` STRUCT_1,STRUCT_2,RED_1,RED_2,NOISE_1,NOISE_2,DENSE_1,DENSE_2,PLANT_1,PLANT_2,RING_1,RING_2,HINT_1,HINT_2 ``
- [`repo/notes/000090-broken-pke-designs/code/grades.csv:16`](../repo/notes/000090-broken-pke-designs/code/grades.csv#L16)  
  `` 2,2,u,u,y,y,y,y,y,y,y,y,n,n,n,n,n,n,21,21,,,,,,,Falcon,Falcon,,,2,2 ``
- [`repo/notes/000090-broken-pke-designs/code/counts.py:66`](../repo/notes/000090-broken-pke-designs/code/counts.py#L66)  
  `` return lambda d: "y" in answers(d, question) and "n" not in answers(d, question) ``
- [`repo/notes/000090-broken-pke-designs/tex/hindsight.tex:5`](../repo/notes/000090-broken-pke-designs/tex/hindsight.tex#L5)  
  `` for five of the 18, one grader said yes and the other was unsure ``
- [`repo/notes/000090-broken-pke-designs/tex/hindsight.tex:9`](../repo/notes/000090-broken-pke-designs/tex/hindsight.tex#L9)  
  `` A grader claimed to recall the fate of the three and of two of the four. ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:50`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L50)  
  `` (∀ d ∈ submissions, d.both named) ∧ count (fun d => d.both named) proposals = (419, 478) ∧ ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:51`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L51)  
  `` count (fun d => d.first.recallsFate = some .y ∨ d.second.recallsFate = some .y) {d ∈ proposals | d.broken} = (70, 82) ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:128`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L128)  
  `` (∀ n ∈ ["AIMer", "Enhanced pqsigRM", "HAETAE"], #{d ∈ submissions | d.name = n} = 2) ∧ ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:190`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L190)  
  `` percent fails {d ∈ proposals | d.special} = 32 ∧ percent fails {d ∈ proposals | d.generic} = 24 ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:218`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L218)  
  `` ∀ e ∈ [("nist2017-sphincs+", 2), ("nist2023-faest", 3), ("nist2017-picnic", 4), ("nist2023-aimer", 5), ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Corrections.lean:130`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Corrections.lean#L130)  
  `` theorem room_for_error : RoomForError := ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:26`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L26)  
  `` count broken {d ∈ submissions | d.special} = (37, 65) ∧ percent broken {d ∈ submissions | d.special} = 57 ∧ ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:27`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L27)  
  `` count broken {d ∈ submissions | d.generic} = (4, 60) ∧ percent broken {d ∈ submissions | d.generic} = 7 ``
- [`repo/notes/000090-broken-pke-designs/tex/table-counts.tex:15`](../repo/notes/000090-broken-pke-designs/tex/table-counts.tex#L15)  
  `` Broken, with every trapdoor or hint called special&37/83&(45\%)&4/42&(10\%)&72/337&(21\%)&10/141&(7\%)\\ ``
- [`repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean:71`](../repo/notes/000090-broken-pke-designs/lean/BrokenDesigns/Statements.lean#L71)  
  `` #{d ∈ proposals | d.brokenIn 2026 ∧ d.both (·.recallsFate = some .n)} = 2 ∧ ``
- [`repo/notes/000090-broken-pke-designs/code/grades.csv:1`](../repo/notes/000090-broken-pke-designs/code/grades.csv#L1)  
  `` rec_1,rec_2,knows_1,knows_2,OTHER_STRUCT_1,OTHER_STRUCT_2 ``

### Disclosure in the notes

- [`repo/notes/000090-broken-pke-designs/README.md:23`](../repo/notes/000090-broken-pke-designs/README.md#L23)  
  `` The gap is probably due in part to hindsight. The models recognized most of the schemes and often knew their fate. ``
- [`repo/notes/000090-broken-pke-designs/README.md:25`](../repo/notes/000090-broken-pke-designs/README.md#L25)  
  `` although a model claimed to recall the fate of five of them. ``
- [`repo/notes/000090-broken-pke-designs/lean/README.md:5`](../repo/notes/000090-broken-pke-designs/lean/README.md#L5)  
  `` Lean does not check the records. ``
- [`repo/notes/000090-broken-pke-designs/lean/README.md:25`](../repo/notes/000090-broken-pke-designs/lean/README.md#L25)  
  `` Two statements have too many cases for that, and need an argument ``
- [`repo/notes/000090-broken-pke-designs/README.md:39`](../repo/notes/000090-broken-pke-designs/README.md#L39)  
  `` taking the models' answers and the outcomes as given. ``

**The 2026 recall fields**

The two graders marked yes on two of the same rows. The five is a union across graders. Each line link points to the raw record.

| Proposal ID | Year | knows_1 | knows_2 | designs.csv | grades.csv |
|---|---|---|---|---|---|
| 2020/628 | 2020 | y | y | [L402](../repo/notes/000090-broken-pke-designs/code/designs.csv#L402) | [L402](../repo/notes/000090-broken-pke-designs/code/grades.csv#L402) |
| 2020/1141 | 2020 | n | y | [L406](../repo/notes/000090-broken-pke-designs/code/designs.csv#L406) | [L406](../repo/notes/000090-broken-pke-designs/code/grades.csv#L406) |
| 2021/1600 | 2021 | y | y | [L439](../repo/notes/000090-broken-pke-designs/code/designs.csv#L439) | [L439](../repo/notes/000090-broken-pke-designs/code/grades.csv#L439) |
| 2024/471 | 2024 | y | n | [L531](../repo/notes/000090-broken-pke-designs/code/designs.csv#L531) | [L531](../repo/notes/000090-broken-pke-designs/code/grades.csv#L531) |
| 2025/1655 | 2025 | n | y | [L589](../repo/notes/000090-broken-pke-designs/code/designs.csv#L589) | [L589](../repo/notes/000090-broken-pke-designs/code/grades.csv#L589) |
| 2025/1681 | 2025 | n | n | [L591](../repo/notes/000090-broken-pke-designs/code/designs.csv#L591) | [L591](../repo/notes/000090-broken-pke-designs/code/grades.csv#L591) |
| 2025/2061 | 2025 | n | n | [L598](../repo/notes/000090-broken-pke-designs/code/designs.csv#L598) | [L598](../repo/notes/000090-broken-pke-designs/code/grades.csv#L598) |

**Census only** · [Entry for 000090](../megaswarm/GLOBAL_CENSUS.json#L1098)

## 7. Goldreich’s function and the encryption algorithms

**000018** · [Post, lines 154–160](../kaepora_blog.txt#L154)

**TRUE**  
The construction omits Goldreich’s function and the scale is impractical. Those are the two central factual claims. The displayed tower is a conservative description of the size. The README places it on the exponent C in λ^C and the paper also bounds the key length directly. In Lean the word “from” expresses an implication from a hardness premise to existence. Such a theorem imposes no requirement to call the function. It neither supplies a general black-box construction nor settles what is possible for SHA-256.

**EXPLICITLY_DISCLOSED**  
The conditional claim, size warning and absence of the function are all in the opening 21 lines. The title is conventional for an existence result. No contradiction with the actual statement was identified.

### Evidence for the factual ruling

- [`repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Statements.lean:12`](../repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Statements.lean#L12)  
  `` def MainTheorem : Prop := ∀ d, 0 < d → GivesPublicKeys (HardToInvert triSumAnd (outputs d)) ``
- [`repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean:62`](../repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean#L62)  
  `` def GivesPublicKeys (assumption : Level → Prop) : Prop := ``
- [`repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean:63`](../repo/notes/000018-pke-from-three-xors/lean/ThreeXors/Paper/Definitions.lean#L63)  
  `` (assumption Polynomially → CCAEncryptionExists Polynomially) ∧ ``
- [`repo/notes/000018-pke-from-three-xors/tex/proof/uniform.tex:351`](../repo/notes/000018-pke-from-three-xors/tex/proof/uniform.tex#L351)  
  `` the five-fold iterated logarithm of the key length exceeds $42\,000$. ``

### Disclosure in the notes

- [`repo/notes/000018-pke-from-three-xors/README.md:11`](../repo/notes/000018-pke-from-three-xors/README.md#L11)  
  `` We prove that if this function is hard to invert, public-key encryption exists. ``
- [`repo/notes/000018-pke-from-three-xors/README.md:13`](../repo/notes/000018-pke-from-three-xors/README.md#L13)  
  `` These are not schemes that anyone will run. For security parameter λ, a key has λ<sup>*C*</sup> bits, where *C* is a constant greater than 2^2^2^2^42000. The result addresses the question of what public keys require. ``
- [`repo/notes/000018-pke-from-three-xors/README.md:21`](../repo/notes/000018-pke-from-three-xors/README.md#L21)  
  `` Goldreich's function is absent from this construction. ``

**Census only** · [Entry for 000018](../megaswarm/GLOBAL_CENSUS.json#L234)

## 8. Secret S-boxes and the quantifiers on size

**000040 / 000041** · [Post, lines 161–165](../kaepora_blog.txt#L161)

**PARTIALLY_TRUE**  
Both notes use the earlier construction and place the named primitives in the assumption. The extreme parameters and absence of a specified usable width or length are real. The MAC discussion changes the sampling question explicitly. Chosen-message behavior does not resolve the random-example premise. The many-round theorem allows a sufficiently large odd width for each round count and a suitable choice of matrices. The paper calls the thousand-round concern a possibility. The post presents it as established. In Lean, “eventually” covers all sufficiently large values without identifying a numerical threshold. That is stronger than proving nothing about fixed values.

**EXPLICITLY_DISCLOSED**  
The READMEs identify the puzzles, the absence of runtime calls and the lack of practical parameters. Both Lean guides explicitly warn that no particular parameter is certified. No claim about deployed AES follows.

### Evidence for the factual ruling

- [`repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md:5`](../repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md#L5)  
  `` An attacker is shown many random messages with their tags, far more than enough to determine the key, and is asked for a table that explains them. ``
- [`repo/notes/000040-pke-from-secret-sbox-cbc-mac/lean/SecretSBoxes/Statements.lean:19`](../repo/notes/000040-pke-from-secret-sbox-cbc-mac/lean/SecretSBoxes/Statements.lean#L19)  
  `` ∀ ε > (0 : ℝ), ∀ᶠ r : ℕ in atTop, ∀ ρ ≥ (r : ℝ) ^ (1 / 2 + ε), GivesPublicKeys (Mac.HardOnAverage r) ρ ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/lean/ManyRounds/Statements.lean:17`](../repo/notes/000041-pke-from-many-sbox-rounds/lean/ManyRounds/Statements.lean#L17)  
  `` ∀ r ≥ 2, ∀ θ : ℝ, 0 < θ → θ ≤ 1 / 4 → ∀ᶠ D in atTop, Odd D → ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/lean/ManyRounds/Statements.lean:18`](../repo/notes/000041-pke-from-many-sbox-rounds/lean/ManyRounds/Statements.lean#L18)  
  `` ImpliesPublicKeys fun u Z => ∃ (K : BinaryField u) (M : ℕ → Fin D → Fin 2 → Matrix (Fin D) (Fin D) K), ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/tex/attacks.tex:33`](../repo/notes/000041-pke-from-many-sbox-rounds/tex/attacks.tex#L33)  
  `` even a thousand rounds might not protect the cipher. ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/tex/attacks.tex:33`](../repo/notes/000041-pke-from-many-sbox-rounds/tex/attacks.tex#L33)  
  `` Still, the theorem gives public keys as long as one choice of matrices is good. ``

### Disclosure in the notes

- [`repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md:28`](../repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md#L28)  
  `` No step of the actual scheme runs CBC-MAC. ``
- [`repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md:42`](../repo/notes/000040-pke-from-secret-sbox-cbc-mac/README.md#L42)  
  `` Even the constant *r* in our proof is more than 2^2^2^2^42000. ``
- [`repo/notes/000040-pke-from-secret-sbox-cbc-mac/lean/README.md:22`](../repo/notes/000040-pke-from-secret-sbox-cbc-mac/lean/README.md#L22)  
  `` The Lean statements that give public keys, here and for the three other constructions below, do not say how large the message length *r* or the width *K* must be. ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/README.md:15`](../repo/notes/000041-pke-from-many-sbox-rounds/README.md#L15)  
  `` Our cipher is not run anywhere in that scheme. ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/README.md:39`](../repo/notes/000041-pke-from-many-sbox-rounds/README.md#L39)  
  `` These constructions are never going to be run. For *r* rounds our proof needs more than 2<sup>*Cr*²</sup> columns, where the constant *C* exceeds 2^2^2^2^42000. AES has a narrow block and a short key, and the result tells us nothing about it. ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/lean/README.md:42`](../repo/notes/000041-pke-from-many-sbox-rounds/lean/README.md#L42)  
  `` Because no width is named, the Lean statements of Theorems 1.1 and 8.2 in effect assume security at infinitely many widths, for a given number of rounds, and say nothing about any one width. ``
- [`repo/notes/000041-pke-from-many-sbox-rounds/README.md:9`](../repo/notes/000041-pke-from-many-sbox-rounds/README.md#L9)  
  `` > **Choose any number of rounds, and then make the array wide enough. If this cipher is secure against known-plaintext attacks, then public-key encryption exists.** ``

**Census only** · [Entry for 000040](../megaswarm/GLOBAL_CENSUS.json#L498) · [Entry for 000041](../megaswarm/GLOBAL_CENSUS.json#L510)

## 9. Runnable KEMs, program length and Rust

**000025 / 000028** · [Post, lines 166–179](../kaepora_blog.txt#L166)

**PARTIALLY_TRUE**  
The model and implementation gaps are real. For 000025 the post misreads the paper twice. The 2¹⁴⁴ limit is on live memory. Program length is counted in instructions and added to execution cost. An additional limit on text, or charging every bit of it, would change the hypothesis. The long unrolled tables and two assumptions are acknowledged. For 000028 the guide explicitly denies formal implication either way. Its 2³⁶³ and 2³⁶⁹ comparisons depend on interpreting description length in bits. The 127-bit comparison is for straight-line query accounting. The paper’s timing warning is conditional. Neither note proves correspondence to the shipped Rust.

**EXPLICITLY_DISCLOSED**  
The index says the schemes have run. Both main READMEs flag differences in the models. “Slightly” in 000025 understates the scale of program expansion, but the Lean guide quantifies it and expressly excludes Rust testing. The eKEM guide describes a hand-written Python comparison on 155 small vectors, distinct from a source proof.

### Evidence for the factual ruling

- [`kaepora_blog.txt:179`](../kaepora_blog.txt#L179)  
  `` the paper’s own $2^{144}$ text bound or bit-level cost model ``
- [`repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md:25`](../repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md#L25)  
  `` ### Schemes that have been run ``
- [`repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md:28`](../repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md#L28)  
  `` - [Constant-noise LPN](../000025-kem-from-constant-noise-lpn/README.md) [000025] and a second decoding assumption jointly give key encapsulation in 18 MB. ``
- [`repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md:30`](../repo/notes/000017-index-of-encryption-and-complexity-notes/encryption.md#L30)  
  `` - [eKEM](../000028-ekem-from-code-equivalence/README.md) [000028] is a different design, which takes 37 MB under a new and stronger version of that assumption. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex:5`](../repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex#L5)  
  `` its length, counted in instructions, plus its number of bit operations ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex:30`](../repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex#L30)  
  `` Suppose that no program with memory below $2^{144}$ ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex:54`](../repo/notes/000025-kem-from-constant-noise-lpn/tex/theorems.tex#L54)  
  `` the formal theorem does not cover an assumption that also limits the text to~$2^{144}$. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/lean/ConstantNoise/Definitions/Machine.lean:147`](../repo/notes/000025-kem-from-constant-noise-lpn/lean/ConstantNoise/Definitions/Machine.lean#L147)  
  `` ∃ (program : List (Instruction Name)) (T : ℕ), (program.length + T : ℕ) ≤ cost ∧ ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/code/implementation/src/lib.rs:77`](../repo/notes/000025-kem-from-constant-noise-lpn/code/implementation/src/lib.rs#L77)  
  `` pub fn decapsulate(&self, ciphertext: &[u8]) -> Option<SharedKey> { ``
- [`repo/notes/000028-ekem-from-code-equivalence/tex/bound.tex:3`](../repo/notes/000028-ekem-from-code-equivalence/tex/bound.tex#L3)  
  `` The length of its description and advice is counted among its steps, along with a final reset of its work space. ``
- [`repo/notes/000028-ekem-from-code-equivalence/lean/EKEM/Definitions/Programs.lean:158`](../repo/notes/000028-ekem-from-code-equivalence/lean/EKEM/Definitions/Programs.lean#L158)  
  `` ∃ t, ∑ l, price (A.instr l).operation + t ≤ T ∧ ∀ input, A.HaltsWithin price input A.start (fun _ => false) t ``
- [`repo/notes/000028-ekem-from-code-equivalence/code/implementation/src/kem.rs:30`](../repo/notes/000028-ekem-from-code-equivalence/code/implementation/src/kem.rs#L30)  
  `` pub fn decaps(par: Params, secret: &mut dyn Read, text: &mut dyn Read) -> Result<Key, Error> { ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/README.md:7`](../repo/notes/000025-kem-from-constant-noise-lpn/README.md#L7)  
  `` A public key and a ciphertext together are 18.2 MB, fourteen times their size in ShannonKEM, and an exchange takes under a minute: with AVX-512, about 11 seconds to encapsulate and 30 to decapsulate. ``
- [`repo/notes/000028-ekem-from-code-equivalence/README.md:35`](../repo/notes/000028-ekem-from-code-equivalence/README.md#L35)  
  `` The proof is in the quantum random-oracle model and counts the steps of algorithms without quantum random-access memory. ``

### Disclosure in the notes

- [`repo/notes/000025-kem-from-constant-noise-lpn/README.md:51`](../repo/notes/000025-kem-from-constant-noise-lpn/README.md#L51)  
  `` Its machine model differs slightly from the paper's, and its solvers are much longer programs. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/README.md:7`](../repo/notes/000025-kem-from-constant-noise-lpn/README.md#L7)  
  `` The drawback of so much noise is that the secret key is extremely sparse and needs a second assumption to protect it. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/lean/README.md:54`](../repo/notes/000025-kem-from-constant-noise-lpn/lean/README.md#L54)  
  `` - The text of the solvers is much longer than in the paper. Loops over the challenges are unrolled, and some functions appear in the text as tables of up to 2^167 lines. The proved bounds on their lengths are about 2^177 lines for SD and 2^210 for LPN. The text counts towards the cost and not towards the memory, as in the paper's model. The theorems therefore do not cover an assumption that also limits the text to 2^144, or one that charges for it by the bit. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/lean/README.md:59`](../repo/notes/000025-kem-from-constant-noise-lpn/lean/README.md#L59)  
  `` The definitions follow the paper's specification, and have not been run against the Rust code or its test vector. ``
- [`repo/notes/000028-ekem-from-code-equivalence/README.md:51`](../repo/notes/000028-ekem-from-code-equivalence/README.md#L51)  
  `` - [Lean proofs](lean/README.md) of correctness and of the security theorem, with the paper's exponents on a different count of steps, which can make the assumption up to about 19 bits stronger and charges a straight-line attacker twice for a query. They leave out the attacks, as well as the implicit rejection and seeds that the Rust program uses. ``
- [`repo/notes/000028-ekem-from-code-equivalence/lean/README.md:58`](../repo/notes/000028-ekem-from-code-equivalence/lean/README.md#L58)  
  `` Theorem 4.2 has the exponents given in the paper, but a different unit, so neither theorem formally implies the other. ``
- [`repo/notes/000028-ekem-from-code-equivalence/lean/README.md:61`](../repo/notes/000028-ekem-from-code-equivalence/lean/README.md#L61)  
  `` This admits more attackers. It also makes the assumption stronger, and the proof uses that, because its solver is unrolled. If the paper's "length of the description" is in bits, a rough count puts that solver at about 2^363 of the paper's steps, and an arbitrary program of 2^350 steps, with lines that may each name a thousand qubits, at up to 2^369. ``
- [`repo/notes/000028-ekem-from-code-equivalence/lean/README.md:62`](../repo/notes/000028-ekem-from-code-equivalence/lean/README.md#L62)  
  `` A straight-line attacker therefore pays twice, which by the paper's count is 127 bits rather than 128. ``
- [`repo/notes/000028-ekem-from-code-equivalence/lean/README.md:54`](../repo/notes/000028-ekem-from-code-equivalence/lean/README.md#L54)  
  `` [copy in Python](../code/checks/definitions.py), made by hand, which reproduces 155 small test vectors of the Rust program. ``
- [`repo/notes/000025-kem-from-constant-noise-lpn/README.md:43`](../repo/notes/000025-kem-from-constant-noise-lpn/README.md#L43)  
  `` A key of 27 rows among 1.4 million is itself a kind of noise ``
- [`repo/notes/000028-ekem-from-code-equivalence/README.md:43`](../repo/notes/000028-ekem-from-code-equivalence/README.md#L43)  
  `` Alice's part of the attack must run in constant time. ``

**Census only** · [Entry for 000025](../megaswarm/GLOBAL_CENSUS.json#L318) · [Entry for 000028](../megaswarm/GLOBAL_CENSUS.json#L354)

## 10. 253 GB, a circuit gap and the 512× headline

**000088** · [Post, lines 180–191](../kaepora_blog.txt#L180)

**PARTIALLY_TRUE**  
The 253 GB, 4.34 versus 4.65, roughly 7% margin and sensitivity to communication charges are correctly reported. The paper’s RAM estimate is about 2³⁴ bit operations after storage. Dividing 2⁴³ by 2³⁴ gives 512, but the numerator counts gates plus random bits. The denominator is a different cost in a different machine model. No elapsed-time benchmark supports “512 times faster.” The paper explicitly allows any circuit within the budget. Repeated passes describe a strategy, never a restriction imposed on every circuit.

**EXPLICITLY_DISCLOSED**  
The main README states the distinguishing criterion, dismisses practical protection, and warns about RAM and communication. Lean uses a close variant with nineteen stages instead of twenty. The README reports runs at toy sizes.

### Evidence for the factual ruling

- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:15`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L15)  
  `` Alice publishes a 253 GB random string. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:7`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L7)  
  `` Alice and Bob together use 2<sup>43</sup> gates and random bits to agree on a 128-bit key. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:25`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L25)  
  `` | Alice and Bob together: the random bit, two passes and some bookkeeping | 4.34 | ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:26`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L26)  
  `` | What we prove that Eve needs, 7% more | 4.65 | ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:31`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L31)  
  `` The lower bound is hard to prove because Eve is not obliged to work in passes. Her circuit can be any tangle of gates and might never compute a seed explicitly. We cannot even argue that she does not know an address *yet*, as her input determines all twenty seeds from the start. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/tex/attacks.tex:4`](../repo/notes/000088-unconditional-key-agreement-concrete/tex/attacks.tex#L4)  
  `` about $2^{34}$ bit operations ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/tex/attacks.tex:6`](../repo/notes/000088-unconditional-key-agreement-concrete/tex/attacks.tex#L6)  
  `` their cost would rise by $23\%$ and we would not have a proven gap at size $2^{43}$. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/lean/ConcreteGap/Statements.lean:22`](../repo/notes/000088-unconditional-key-agreement-concrete/lean/ConcreteGap/Statements.lean#L22)  
  `` ∃ P : ℕ → Protocol 128, PolyTime P ∧ HasGap P 1.07 (2 ^ 43) ∧ HasGap P 1.156 (2 ^ 50) ∧ HasGap P 1.25 (2 ^ 87) ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/lean/ConcreteGap/Definitions.lean:73`](../repo/notes/000088-unconditional-key-agreement-concrete/lean/ConcreteGap/Definitions.lean#L73)  
  `` ∀ eve : (P.PublicNode → F2) × (Fin k → F2) → F2, HasCirc eve S → ``

### Disclosure in the notes

- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:7`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L7)  
  `` no smaller circuit of such gates can tell the key from random with advantage above 2<sup>−40</sup>. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:9`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L9)  
  `` Seven percent is worthless as protection ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:43`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L43)  
  `` The theorem is specific to circuits. A computer with random-access memory avoids passes entirely. It stores the string and reads less than a thousandth of it to find the key. We also treat communication as free. A charge of one gate for each bit sent would erase the 7%. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:50`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L50)  
  `` It also generates the parties' circuits, which we have run at toy sizes. ``
- [`repo/notes/000088-unconditional-key-agreement-concrete/README.md:51`](../repo/notes/000088-unconditional-key-agreement-concrete/README.md#L51)  
  `` - [lean](lean) formally proves the 7%, the 15.6% and the 25%, by the same argument, for a close variant of the protocol. At size 2<sup>43</sup> the variant has nineteen seeds in place of twenty. The attacks are not formalized. ``

**Census only** · [Entry for 000088](../megaswarm/GLOBAL_CENSUS.json#L1074)

## Recount method

For 000014 I summed the defined and stated columns in [clauses.tsv](../repo/notes/000014-standards/results/clauses.tsv#L5) separately. The 1,711 total excludes the present and refuted columns. I did not treat the two wrong-value flags as two additional omissions.

For 000090 I joined [designs.csv](../repo/notes/000090-broken-pke-designs/code/designs.csv#L1) and [grades.csv](../repo/notes/000090-broken-pke-designs/code/grades.csv#L1) by ID. Grades 4 and 5 are special. I counted competition entries as submissions, kept ePrint proposals separate and used only the broken outcome for the main rates. Recognition requires both name fields. Recall requires at least one yes. For either PLANT or HINT, a flag requires at least one yes and no negative answer. This reproduces the study’s coding without certifying any historical outcome.
