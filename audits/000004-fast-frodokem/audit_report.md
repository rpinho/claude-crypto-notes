# Fast FrodoKEM · Lean 4 claim-vs-proven audit

**Verdict — 165 of 199 public claims independently typechecked.** All 162 assembly-project claims passed, including the four properties of each of 40 routines. The Rust project's three standards equivalences also passed. One documentation detail understates the AVX-512 Keccak result. Section 4 gives an executable example. The remaining 34 Rust-project claims have matching statements and proof source. Their build stopped during dependency resolution. I found no verified contradiction, unsatisfiable main premise, hidden proof axiom or undisclosed implementation bug in the checks completed here.

**What this establishes.** The strongest reproduced result is total functional correctness and constrained execution traces of the specified bytes in the stated processor model, under the call conditions below. The draft transcription, actual Rust calls, compilation and instruction timing require separate evidence. The authors expressly exclude security of the KEM itself (`SOUNDNESS.md:5–12,139–145,249–261`). This audit covers functional verification and interoperability. It does not assess the hardness of LWE or the security of the cryptographic primitives.

**Source root** — `<repo>/notes/000004-fast-frodokem`. All source references below are relative to this exact path, with 1-based lines. Paths starting with `../` resolve from the same directory.

**Audit root** — `<audit_root>/megaswarm_wave2_applied/000004-fast-frodokem/results/`. Linked logs and appendices are here. The note's own `results/check-full.txt` is historical evidence. I built from copies under the audit root. The initial and final source file lists match, and all 473 original Lean files still match the recorded digests.

## Evidence and coverage

| Claim group | Local result | Scope |
|---|---|---|
| C1–C5 | **160/160 proved** | 21 x86-64 and 14 Arm Frodo routines plus 3 x86-64 and 2 Arm Keccak routines, four theorems each |
| Assembly standards bridge | **2/2 proved** | Ten-round cipher with supplied round keys and Keccak-f[1600] |
| Rust standards bridge | **3/3 proved** | AES-128 including schedule, SHAKE128 and SHAKE256 |
| C6–C8 and API facts | **29 source-reviewed** | 16 Standard, 12 Ephemeral, 1 OUTPUTS. Aeneas translation, including result, error and draw-count specifications |
| C9, converse, C10 | **3 source-reviewed** | Printed predicate definitions compiled. One arithmetic subproof independently reproved. All twelve positive known answers passed the executable transcription |
| Machine-to-Rust joins | **2 source-reviewed** | Conditional implications from the `Calls` relation |
| C11–C13 | **Bounded checks or tests** | No Lean claim of binary-wide constant time or general secret erasure |

The [complete signature appendix](signatures.md) gives each fully qualified name, absolute statement and proof locations, exact theorem header and corresponding `def … : Prop`. The [numbered hypotheses appendix](hypotheses.md) expands the shared predicates, 15 contracts, generated KEM lemmas, machine steps, key types and both auxiliary join proofs. [Coverage by theorem](coverage.tsv) separates checked and source-only rows. [Claims](claims.tsv) is the searchable statement index. These appendices are part of this report.

I scanned all **92,797 lines in 473 Lean files** (377 in `lean/`, 96 in `lean-rust/`) for imports, declarations and trust-sensitive constructs. I traced the principal definitions, proofs and witnesses manually. Manual review concentrated on the exported propositions and their dependencies. I did not read every tactic by hand. [Per-file hashes and imports](files.tsv), [declaration index](declarations.tsv), [scan results](scan.log) and [keyword locations](keywords.tsv) document coverage. `lean/All.lean` imports every expected non-tool module. All 199 challenge names pair one-to-one with solution declarations and are named in the respective lock files. I recomputed the assembly lock only.

## 1. Reproduced proofs

### The machine-level contract

`README.md:14,110–125` and `SOUNDNESS.md:29–77` correspond to `lean/Challenge.lean:74–609` and `lean/Solution.lean:41–646`. Each exported theorem has a named proposition as its type. For example, in namespace `FrodoAsm.Solution` at `lean/Solution.lean:121,126,400,556` the headers are

```lean
theorem X86.FRODO_AES_SA_WINO_SUBROUTINE_CORRECT : Challenge.X86.FRODO_AES_SA_WINO_SUBROUTINE_CORRECT
theorem X86.FRODO_AES_SA_WINO_SUBROUTINE_SAFE : Challenge.X86.FRODO_AES_SA_WINO_SUBROUTINE_SAFE
theorem X86.FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT : Challenge.X86.FRODO_AES_SA_WINO_SUBROUTINE_CONTRACT
theorem X86.FRODO_AES_SA_WINO_SUBROUTINE_STACK : Challenge.X86.FRODO_AES_SA_WINO_SUBROUTINE_STACK
```

The four definitions at `lean/Challenge.lean:140–144,364–365,511–512` specialize `aes_correct frodo_aes_sa_wino_mc aes_sa_product high_zero`, `aes_safe`, the Wino contract and a 144-byte frame. The important quantifiers follow.

* **CORRECT (C1, C3, C5).** For every initial state and sequence of undefined results, given matching code bytes, code and stack alignment, initial PC, SP, return link, argument registers and memory precondition, there exist a step count, final state and events of a successful `runM`. Each event PC is inside the code. The final PC is the return address, SP changes by the convention's pop, non-scratch registers are preserved, memory outside the named writes is unchanged, and the postcondition holds. No uniform step bound is claimed. See `lean/Spec/Call.lean:42–68,78–100` and `lean/Spec/Basic.lean:26–34` for modular 64-bit regions. Writable regions are pairwise disjoint and avoid code, the return slot and the read-only regions listed in the separation premise. See §4 for a table that can overlap the output. Read-only regions need not be pairwise disjoint. Arm includes the landing pad and requires 4-byte code alignment and 16-byte stack alignment for calls. x86 pops eight bytes.
* **SAFE (C2, C4, C5).** The trace function is chosen before the data. For fixed public arguments and locations it gives equal events for all matching entry states, with a trivial data precondition. Every nonempty access lies in an allowed region for its direction. See `lean/Spec/Call.lean:17–21,70–73,104–106`, `lean/Spec/X86Statements.lean:37–49,197–210` and `lean/Spec/ArmStatements.lean:37–46,97–109`. “Any memory” retains the code and ABI hypotheses. Some Arm traces omit SP when no frame is used.
* **CONTRACT.** `lean/Spec/Contracts.lean:23–39,47–85,96–131` uses `∀ pc sp ra mem, ready … mem → call_correct … ∧ ∃ evs, call_safe …`. A ready memory supplies the printed precondition, correct tables and separation. The functional call starts in that memory. Once such a witness exists, the safe call ranges over every matching memory, even one failing the data predicate. One cannot drop the outer `ready` premise. `lean/Gen/Verus.lean:392–735` gives the 15 contracts, including their reference regions.
* **STACK.** `lean/Spec/Stack.lean:18–42` requires a return suffix and quantifies over runs with code present and aligned, up to first arrival at the final return with no previous code store. SP is restored at that address. For earlier steps SP is at the frame bottom or still at entry with a quiet prefix or suffix. Quiet means no memory access or reported leak. This is a prefix invariant. Return existence comes from the call proofs. `lean/Witness/StackRuns.lean:15–31` combines the conditions.

### Routine-specific hypotheses

| Family | Exact source | Additional conditions and result |
|---|---|---|
| Both samplers | `lean/Spec/X86Statements.lean:24–49`, `lean/Spec/ArmStatements.lean:26–46`, `lean/Gen/Verus.lean:392–405` | Positive byte length divisible by 128. Correctness bounds 12 table words by 32767. The printed contract also caps length at 65536. |
| x86 AES AS and SA | `lean/Spec/X86Statements.lean:180–210`, `lean/Spec/Frodo.lean:48–72,113–120,141–153`, `lean/Spec/X86Tables.lean:23–26` | n in {640, 976, 1344}, rate 136 or 168, blocks ≤ 46, 116 or 159 respectively. Input and output each 16n bytes, 176 round-key bytes, stream of blocks × rate bytes, scratch 30976 + 16n bytes, frame 144. Product modulo 65536 and specified stream from the supplied state. No key-schedule premise tying arbitrary keys to a seed here. |
| x86 stored rows, SHAKE and sponge | `lean/Spec/X86Statements.lean:52–176`, `lean/Challenge.lean:146–204` | Stored rows use 2n ≤ stride ≤ 4096, AS count 4 or 8, SA fixed 4 or 8 with first + count ≤ n. SHAKE uses 1–16 blocks, 168 × blocks + 8 ≤ stride ≤ 4096 and first + lanes ≤ 65536. Sponge uses 1–1024 blocks and rates 0, 136 or 168. Zero rates disable the respective data obligations. |
| Arm preparation and tiled AES | `lean/Spec/ArmStatements.lean:17–21,50–154`, `lean/Spec/Frodo.lean:175–205,220–223`, `lean/Challenge.lean:236–258,284–294` | Preparation needs small entries (absolute value ≤ 12). Products need the operand representation, matching index terms for the direction and round keys, and round constants. Dot needs small entries and length 16n. MLA's standalone `suits` is True, while its contract also requires small entries. AS writes 4 or 8 rows with 4p ≤ count and first + count ≤ n. SA uses p ≤ 2, first divisible by 8 and first < n. Dot SA may write its table and must preserve the specified contents. |
| Arm stored rows and squeeze | `lean/Spec/ArmStatements.lean:156–246`, `lean/Challenge.lean:260–282,296–312` | AS takes four rows. SA requires first and count divisible by 4, 4 ≤ count ≤ 24, first + count ≤ n. Both require 2n ≤ stride ≤ 4096. Squeeze has 2, 3 or 4 streams, positive blocks and 168 × blocks ≤ stride ≤ 4096. |
| Five Keccak routines | `lean/Spec/X86Statements.lean:213–282`, `lean/Spec/ArmStatements.lean:248–267`, `lean/Spec/Keccak.lean:21–38` | One 25-lane state or two states for the AVX2 pair. Correctness requires the constants, plus the pair's count table. Each state gets Keccak-f[1600]. |

The 14 AVX-512 results additionally zero vector registers 16–31, through `high_zero` directly or as `Left` (`lean/Challenge.lean:86–222`, `lean/Spec/X86Statements.lean:19–21,157,270`). Other `fun _ => True` arguments disable that optional register postcondition only. The product and memory conclusions remain. Wiping other registers, frames and heap is outside these claims (`SOUNDNESS.md:73,115`).

### Mathematical and standards claims

* The fused-loop description in `README.md:18–43` gives AS and S′A plus the surrounding noise addition. For n = 976, n²/8 = 119,072 blocks and 8n² = 7,620,608 multiply-adds. Both moduli divide 65536. The assembly result concerns the product. The printed full algorithms add the noise (`lean-rust/Rust/Gen/Kem.lean:165–184,304–328`).
* The two-round identity in `README.md:45–57` is a theorem. `FrodoAsm.Frodo.aes_state_skip` allows arbitrary reference indices, and `aes_F_xor_G` and `aes_tail_F_G` impose i,j < 65536 and, for the latter, matching round keys through round 10 (`lean/Proof/Frodo/Aes.lean:299–311,335–348`). The table count 976 + 122 = 1098 follows. The statement about extending this particular sharing to round 3 is design commentary.
* Winograd's equality in `README.md:59–71` follows by expanding and cancelling in a commutative ring. `lean/Proof/X86/Routines/FrodoAesSaWino.lean:61–65` proves the accumulator version on 16-bit words. [Boundaries.lean](Boundaries.lean#L15) independently proves the two-term form. The checker for deferred Keccak rotations has soundness and evaluation lemmas at `lean/Proof/Frodo/KeccakTerm.lean:778–790,875–889`. These support output equivalence. They do not establish latency.
* `FrodoAsm.Solution.Verus.CIPHER` and `.KECCAK_P` quantify over every `[Verus.Unspecified]`, with input lengths 16 and 176 bytes, or 25 lanes (`lean/Challenge.lean:465–471`, `lean/Solution.lean:520–524`). `FrodoRust.Solution.AES_128` requires 16-byte key and input. `SHAKE128` and `SHAKE256` allow any byte list and natural output byte count (`lean-rust/Rust/Challenge/Standards.lean:10–16`, `Solution/Standards.lean:8–10` in the same Rust tree). All five compiled locally.

## 2. Proof source reviewed with incomplete local replay

Here `R/` abbreviates `lean-rust/Rust/`. The exports are in `FrodoRust.Solution`. Within each family the header is `theorem NAME : Challenge.FAMILY.NAME`. [Signatures](signatures.md) includes the full text for both families. The translated functions appear in `R/Gen/Funs.lean:4262–4310,4386–4410,5304–5327,5438–5463,5703–5725,5992–6119`. The note reports agreement of the translations across two architectures and both debug-assertion settings (`SOUNDNESS.md:96,213–222`).

| Claim | Methods and exact locations in R | What the statements require and give |
|---|---|---|
| C6a | Standard and Ephemeral `GENERATE`, `Challenge.lean:19–23,119–123`, `Solution.lean:14–17,114–117` | For every algorithm and starting read count n under `[Unspecified] [Outside] [Contracts]`, the final count is n + 1. Success iff accepted. The key has the requested algorithm and KeyGen's private bytes on the seed prefix. |
| C6b–c | `FROM_BYTES`, Standard `FROM_SEED`, `Challenge.lean:26–34,126–128`, `Solution.lean:18–24,118–120` | Byte input succeeds iff the encoded length, support and pkh checks hold. Success preserves those bytes. Seed form requires exact length and recomputed seed form, then yields KeyGen's private encoding. See `Gen/Kem.lean:330–358`. |
| C6d and API | `Challenge.lean:37–63,96–112,131–143,176–199`, `Solution.lean:25–67,98–108,121–138,169–190` | Exported forms are loadable. Public part agrees, with a KeyGen equality for represented seeds. Public import checks length. Additional claims cover public bytes and cloning where provided, names, algorithms, lengths, ciphertext views and secret exposure. Ephemeral has no seed form. |
| C7 | `ENCAPSULATE`, `ENCAPSULATE_WITH`, `Challenge.lean:66–79,146–159`, `Solution.lean:68–83,139–154` | Requires `Public key`. One draw, accepted iff success, Encaps on the message and salt prefixes, with output lengths. The closure version assumes the supplied callback meets the postcondition on the specified secret when accepted. |
| C8 | `DECAPSULATE`, `DECAPSULATE_WITH`, `Challenge.lean:82–93,162–173`, `Solution.lean:84–97,155–168` | Requires `Private key seed`. API success iff ciphertext length matches. The result is Decaps on the encoded key, including the implicit-rejection case. The closure version assumes its callback postcondition on that secret for valid lengths. |

**How strong are the premises?** `R/Spec/Keys.lean:16–29,36–49,56–65` defines eligible key values by successful API histories, allowing different earlier environments. `OkIff` constrains success and the postcondition, leaving the error payload unspecified. `R/Spec/Views.lean:16–25` drops a 32-byte prefix and excludes the final eight bytes to define the secret view. `R/Spec/Outside.lean:33–60,91–112` models guards, barriers, wiping, selected variants, addresses and indexed draws. A successful 112-byte read must have seven individually nonzero aligned 16-byte pieces (`R/Gen/Kem.lean:360–367`). This allows zero bytes within a piece. `R/Proof/Code/Draw.lean:113–122` states the read count and acceptance equivalence. A read count in this state model cannot certify entropy or freshness.

**The join is conditional.** The precise propositions at `R/Challenge/Join.lean:10–12` are

```lean
def X86_CALLS : Prop := ∀ [Unspecified] [Outside], Calls X86.Step → Contracts
def ARM_CALLS : Prop := ∀ [Unspecified] [Outside], Calls Arm.Step → Contracts
```

`R/Solution/Join.lean:8–34` assembles the architecture-specific contract proofs. `R/Spec/Contracts.lean:16–127` restricts obligations to the chosen variants and arguments satisfying `requires`. `R/Spec/Calls.lean:15–33` illustrates the stronger antecedent. It already requires successful translated results and memory views agreeing with some corresponding machine step. `Ran` in `R/Spec/Machine.lean:16–26` requires loaded code, alignment, layout, arguments, a return address outside the code, and an actual first-arrival run. Arm's paired permutation preserves both states between calls (lines 152–156). `R/Proof/Machine.lean:55–85,115–153` and `R/Proof/Calls.lean:9–20` explain how these runs give the obligations. There is no proof here that an arbitrary compiled Rust call satisfies `Calls`. This boundary is disclosed in `SOUNDNESS.md:96,109–117,127–135,226–231`.

### C9, its converse and C10

The exact solution headers at `R/Solution.lean:192–196` are

```lean
theorem CORRECT : Challenge.CORRECT
theorem FAILS_OUTSIDE_MARGIN : Challenge.FAILS_OUTSIDE_MARGIN
theorem ACCEPTS_ONLY_ENCAPSULATIONS : Challenge.ACCEPTS_ONLY_ENCAPSULATIONS
```

`R/Challenge.lean:202–208` quantifies each over `[Unspecified]` alone. There is no `Outside`, oracle, randomness distribution, computational assumption or assembly contract in these statements. `R/Gen/Kem.lean:433–476` gives the exact underlying predicates, reproduced in [hypotheses.md](hypotheses.md).

1. **C9** quantifies `set seed u salt`. Lengths must be `seed_len (params set)`, `len_sec / 8` and `len_salt / 8` respectively. For all 64 entries, the integer error S′E + E″ − E′S must satisfy −q ≤ error × 2^(b+1) < q. Then with the pair from KeyGen and the ciphertext and secret from Encaps, Decaps returns that secret. The source factors matrix cancellation, decoding, repacking and seed splitting (`R/Proof/Math/Correct.lean:91–184,231–377`, `R/Proof/Math/Inverse.lean:17–95`). Its probability of failure is outside the theorem.
2. **Converse** adds i,j each in [0,8) and tests the **centered residue** of one error outside the margin. It concludes equality to the rejection hash **or** existence of a different same-length message under the same public key and salt yielding that ciphertext. It does not assert that every failure of the raw bound implies a different output. See `R/Gen/Kem.lean:391–408,445–463` and `R/Proof/Math/Correct.lean:379–467`.
3. **C10** quantifies `set sk c`, requiring exact private and ciphertext lengths and correct embedded pkh. It needs neither generation history nor a support bound. With the salt suffix taken from c, some message of length `len_sec / 8` encapsulates to the pair (c, Decaps output), or that output equals SHAKE of c concatenated with s. `R/Proof/Math/Correct.lean:469–518` splits on re-encryption equality and invokes pack/unpack inversion. These are output equalities. They do not require the alternatives to be disjoint or expose a branch flag. Read “rejects” at `SOUNDNESS.md:103–105` in this output sense. The actual selection is defined at `R/Gen/Kem.lean:238–266`.

## 3. Disclosed assumptions, tests and remaining limits

| Boundary | What must be trusted or assumed | Disclosure in SOUNDNESS.md |
|---|---|---|
| T1 | Lean kernel, statements, standards definitions in note 000014 and processor semantics in 000015. Sail transfer has its own single-core, no-interrupt, page, mode, flag and address restrictions. The smaller working model is bridged, e.g. `lean/Proof/Bridge/X86/Statements.lean:17–57` and `lean/Proof/Arm/Entry.lean:48–80`. | 179–193. No direct Sail theorem in this note. |
| T2–T3 | Draft and standards transcription, typed Verus log, printer and sequence/integer interpretation. The equivalences link particular formal definitions. Agreement with external prose still requires review. | 195–205 |
| T4–T5 | Keccak dispatch, wrappers, feature detection, layout and disjointness from the ABI, inline assembly and argument-generation script. | 207,226–231 |
| T6, T10 | Compiler, assembler, linker, Verus/Z3 and erasure. Lean separately relies on patched Charon/Aeneas translation, library and external models. Equal arguments give equal routine/address results during an operation, external operations are assumed to return under their conditions, destructors are omitted. | 209–222 |
| T7–T8 | Honest random source, Verus draw log, support code, wiping and barriers, MXCSR/DIT, stack space or guard page. The model does not count unrelated threads or callbacks. Allocation, unsupported CPUs and caller panics are excluded. | 233–241,259 |
| A1, T9 | Operand-independent instruction timing under configured modes, subject to exceptions. Dynamic tracer and taint evidence depends on tools, builds, inputs and processors. | 139–160,243,261 |

**Axioms and vacuity.** All 162 assembly exports and all three reproduced Rust exports report exactly `[propext, Classical.choice, Quot.sound]`. The statement closures import no proof or witness modules. The source scan found no `sorry` admission, `axiom`, `opaque`, `native_decide`, `admit`, or existing `#print axioms` in the note. Four `partial` functions are inspection utilities at `lean/tools/Frames.lean:12,27`, `lean/tools/Lost.lean:21` and `lean/tools/Runs.lean:18`. `lean/tools/Lost.lean:48,51` looks for the name `sorryAx` and has an unsafe tool entry point. `lean/tools/Frames.lean:47` runs a metaprogram. None supplies a proof of an export.

`lean/basis.txt:3,5–36,49` lists the inherited opaque string append, measured recursions, rotation search, a working-model predicate with a base constructor, and an independent-checker exception for a witness. `lean-rust/basis.txt:3–8,39–41` additionally lists platform width, sequence propositions and witness selection. The sequence propositions have proofs in `lean/Witness/Verus.lean:28–84` and `R/Witness/Vstd.lean:11–17`. `Unspecified` is an explicit parameter with a choice law and fixed conventions for invalid indices (`lean/Spec/Verus.lean:19–59`), with concrete instances at `lean/Witness/Verus.lean:109–133`. The Rust source scan cannot substitute for a dependency audit of missing libraries.

The local run check found corresponding machine witnesses for 162 claims (`lean/tools/Runs.lean:32–83`). Examples include all 512 contract sampler lengths and the three tables (`lean/Witness/X86Calls.lean:35–59`), constructed Arm tables and tiled counts (`lean/Witness/ArmCalls.lean:194–241`), and concrete memory placements (`lean/Witness/Start.lean:18–46`). These show meaningful instances. They do not certify every actual caller. On the Rust side `R/Witness/Closed.lean:10–29` constructs a simultaneous environment with the four key kinds, `R/Witness/Keys.lean:22–45` covers accepted and refused draws, and `R/Witness/Machine.lean:271,488` supplies machine-call witnesses given the claims. Those Rust proofs remain locally unverified. See `SOUNDNESS.md:263–300` for the authors' negative controls and surviving mutations.

**C11–C13 and timing.** C11 is bounded Kani evidence for arguments, tables, counts and feature guards, with slices up to 2²⁰ elements versus the stated maximum 172,032 (`SOUNDNESS.md:109–117`). C12 tests compiled branches, addresses, shift counts and division, with exceptions for seedA, draw failure and key loading (`writeup/5-constant-time.md:36–42`). C13 tests remaining secrets in registers, dead stack and freed heap. `README.md:127–140` and `SOUNDNESS.md:75,145–160,261` disclose the observer's eleven selected rules and omissions for reloads, vector multiplies, dot products and high halves. MXCSR, transient loads, reload effects, prefetching, store bypass and allocator behavior remain separate concerns. The authors report no detectable whole-operation difference on twelve processors and up to 0.2% in smaller tests. No timing or erasure theorem follows from the trace result.

**Caller and performance claims.** `README.md:5–14,142–149` presents plain LWE and standards status as background, twelve draft-03 sets, little-endian 64-bit Linux with required CPU features and no portable fallback. It puts stored-key authentication, public-key screening beyond length, identity/transcript binding, fresh complete draws and the ephemeral limit below 256 ciphertexts on callers. The loader checks support and pkh, without certifying matrix correspondence, set identity or the rejection secret (`SOUNDNESS.md:253–259`). The note's interoperability and platform claims are distinct from its formal results.

`README.md:7–12,37–43,55–57,67–108,151–159` describes register fusion, reduced AES work, nine versus sixteen multiplies, overlapping SHAKE, parallel row streams, measured port limits, scheduling and a loaded-word lint. For 976-AES on Zen 5 it reports 108 µs encapsulation including 18 µs key loading and 70 µs loaded-key decapsulation versus a modeled 119 µs serial baseline. The SHAKE example takes 332 µs for decapsulation. The eleven-processor comparison and eight-processor follow-up compare liboqs, PQCrypto-LWEKE and wolfSSL, with build, salt, cold-call, sibling-load and clock qualifications. These ratios, the P-384 and ML-KEM comparisons, the historical and standardization claims and the performance of the alternative kernels were neither formal obligations nor independently benchmarked or externally verified here.

## 4. Verified differences and simplifications

**One conservative paraphrase in the documentation.** `SOUNDNESS.md:66` describes separation from all read-only regions for CORRECT and SAFE. The AVX-512 one-state Keccak pair of propositions at `lean/Challenge.lean:218–222` uses `separate convention mc pc sp [] [(a, 200)]` at `lean/Spec/X86Statements.lean:265,276`. The constants are still read at rc (lines 269,280). The source comment at lines 261–262 explicitly allows overlap because the table has already been loaded when the routine stores.

[Aliasing.lean](Aliasing.lean#L11) instantiates both actual solution theorems (`lean/Solution.lean:222–226`) with **a = rc = page 2**. It proves that the 192-byte table and 200-byte state overlap, that the call from a state beginning with the correct constants returns the correct permutation with high registers zero, and that the safety witness holds for this layout. The witness uses `lean/Witness/Start.lean:18–49,169–172` and `lean/Witness/X86Calls.lean:22–31`. [Lean accepted it](aliasing.log) with only the three standard axioms. This refutes a reading that separation is necessary in every standalone theorem. The published theorems remain true. The printed contract retains the stricter rule (`lean/Spec/Contracts.lean:23–27,80–81`). No change to the Rust calling convention is implied.

**No further verified gap.** Three checks clarify boundaries that the authors disclose.

* [Boundaries.lean:45–47](Boundaries.lean#L45) proves that 65,664 bytes satisfies the raw sampler's numeric condition while failing the printed contract. This is the distinction at `SOUNDNESS.md:117`. It says nothing about whether an arbitrary memory layout is suitable.
* [Boundaries.lean:20–43](Boundaries.lean#L20) proves the margin for every `ParamSet` and `Unspecified`. The intervals are [−4096, 4096) at 640 and 976 and [−2048, 2048) at 1344. The negative endpoint is accepted and the positive endpoint excluded. This checks the predicate alone, without assuming a probability model.
* [KeyLayout.lean:6–10](KeyLayout.lean#L6) proves that the draft-encoding `is_loadable` predicate is identical for all four sets sharing a level. This confirms the caller obligation at `SOUNDNESS.md:255–257`. The claim concerns draft encodings, excluding seed forms.

**Substantial proof simplification.** [Short.lean](Short.lean) retains the section parameter and the exact five-line header of `FrodoAsm.Verus.Kem.lemma_off_margin` in `lean-rust/Rust/Proof/Math/Inverse.lean:96–100`. Its proof replaces lines 101–138 with

```lean
  cases level <;> simp only [column] at h1 <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases h.1 <;> omega
```

The file imports only `Rust.Gen.Kem`. It does not use the original lemma. [Lean's output](short.log) prints the type, flags the unused section parameter and reports only standard axioms. [Boundaries.lean:7–13](Boundaries.lean#L7) also gives a shorter proof of `fits8_of_small` (`lean/Proof/Frodo/Products.lean:106–120`) by comparing natural-number values and using `omega`. Both are independent checks. No source proof was replaced.

## 5. Commands and results

The host was Darwin arm64, Lean 4.34.1 commit `5045d0056413266e57c625dcd7c365b10e377c52` and Lake 5.0.0-src+5045d00 ([versions](versions.log)). [stage.sh](stage.sh) copied the projects and local path dependencies from notes 000014 and 000015. The working directory for assembly commands was `build/notes/000004-fast-frodokem/lean` under the audit root. `$out` denotes the absolute audit root. Selected verbatim outputs follow.

```text
$ lake build +Proof.One
Build completed successfully (155 jobs).
$ lake build
Build completed successfully (423 jobs).
$ lake env lean "$out/FrodoAsmAxioms.lean"
'FrodoAsm.Solution.X86.FRODO_SAMPLE_SUBROUTINE_CORRECT' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrodoAsm.Solution.X86.FRODO_SAMPLE_SUBROUTINE_SAFE' depends on axioms: [propext, Classical.choice, Quot.sound]
$ lake env lean tools/Frames.lean
120 claims
$ lake env lean --run tools/Runs.lean
162 claims
$ python3 ../../../tools/lean/check.py audit basis built spec lock
PASS audit: 419 modules, 32426 theorems; listed: 1 statement opaque
PASS basis: listed: 109 statement count, 9 statement ends, 1 statement shown
PASS built: 93 types; listed: 1 statement unbuilt
PASS spec: 96 modules; listed: 5 module entry, 61 module instance, 29 module syntax, 31 module unreached
PASS lock: 916 statements, 15401 lines of definitions under them
$ python3 tools/routines.py --check
routines.py: 162 claims, 40 routines, 15 contracts
```

[Sampler build](one.log) · [Full assembly build](assembly.log) · [Exact-type and axiom commands](FrodoAsmAxioms.lean) · [All 162 outputs](axioms.log) · [Frame sizes](frames.log) · [Runs](runs.log) · [Shared audit](shared.log) · [Routine coverage](routines.log). [Extra checks](extras.log) show exit 0 for `lake env lean tools/Lost.lean`, `lake build +Vectors`, `lake env leanchecker Solution` and `lake env leanchecker Proof.One`. The last two are targeted module rechecks. Total job, imported module, witness and public claim counts measure different things.

**Local platform adjustment.** The shared Python helper failed at `../../tools/lean/note.py:11` when it tried to raise the stack limit ([initial error](shared-initial.log)). I omitted just that call in the copied helper ([diff](platform.diff)) and ran [shared.sh](shared.sh) with the existing stack limit. The shared scanner, Lean files, lock files and predicates were unchanged. The linker warned about a missing search directory and produced a working scanner.

**Rust project.** In the copy of `lean-rust/`, `lake build` returned exit 1 before elaboration ([rust.log:1–11](rust.log)).

```text
info: mathlib: cloning https://github.com/leanprover-community/mathlib4
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
```

The pinned revision is `d13f23b723b8a846827a245b89c10fc7d3f11612`. The required local Aeneas library was absent (`lean-rust/lakefile.toml:14–22`, `R/Spec/Types.lean:1`). The mathematics also imports Mathlib tactics (`R/Proof/Basic.lean:1–6`). [subset.sh](subset.sh) compiled six unchanged modules with Lean using the assembly Lake path and a separate output directory. [Subset.lean](Subset.lean) checked the two sampler types, two assembly equivalences, selected helper axioms and three Rust-project equivalences. [subset.log:17–33](subset.log) ends with

```text
'FrodoRust.Solution.AES_128' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrodoRust.Solution.SHAKE128' depends on axioms: [propext, Classical.choice, Quot.sound]
'FrodoRust.Solution.SHAKE256' depends on axioms: [propext, Classical.choice, Quot.sound]
FrodoAsm.Verus.Kem.lemma_correct_for_seed [Verus.Unspecified] : Prop
FrodoAsm.Verus.Kem.lemma_fails_outside_margin [Verus.Unspecified] : Prop
FrodoAsm.Verus.Kem.lemma_accepts_only_encapsulations [Verus.Unspecified] : Prop
exit 0
```

The final three lines of types are predicate checks. [FrodoRustAxioms.lean](FrodoRustAxioms.lean) contains the full project query for an environment with those dependencies. I did not obtain an axiom result for the remaining 34. For the standalone checks I used `bash check-lean.sh FILE.lean` from this directory ([runner](check-lean.sh), [boundary output](boundaries.log), [key layout output](keylayout.log)).

**Independent byte and specification checks.** `python3 scan.py` decoded each generated byte list or little-endian Arm word list. `python3 assemble.py` cross-assembled each original source using Apple clang 21 for Linux ELF, rejected relocations targeting .text and compared section lengths and SHA-256 with the manifest. [Byte map](bytes.tsv) and [all commands](assemble.log) record 24 x86-64 and 16 Arm matches. This checks object text. It does not check the linked Rust library or its separately prefixed Arm landing pad (`SOUNDNESS.md:193`).

`bash spec.sh` ran six [specification tests](spec.log), including FIPS examples, all sampler words at each level, encodings, routines and counts (`tools/spec/test_answers.py:70–265`). `bash kat.sh` executed [a positive-vector driver](kat.py) using the note's Verus-to-Python evaluator, hashlib SHAKE and macOS CommonCrypto AES after an AES example check. For Botan case 0 of every set (`code/tests/vectors/frodo.txt:4,31,58,85,112,139,166,193,220,247,274,301`), the public key, private key and ciphertext digests, secret, round trip, and the C9/C10 premises and conclusions agreed ([12 passes](kat.log)). The C10 existential was supplied the original message. These tests show actual positive instances in the executable transcription only. No compiled Rust execution, rejection-path coverage or proof replay is inferred from them.

**Historical evidence only.** `results/check-full.txt:107–137,146–187` in the source reports assembly and Rust builds, replay, independent kernels, translations, Verus and Kani. `check.sh:107–110,249–277` and `SOUNDNESS.md:329–363` separate these stages. I did not run the Linux-specific full suite, regenerate Aeneas, run independent external kernels, or rerun Verus, Kani, fuzz, mutation or timing campaigns. [Final consistency checks](verify.log) reconcile the files, export counts, logs, statement header and known-answer cases.
