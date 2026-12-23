# Lean 4 claim-vs-proven audit · 000015-processor-model

**Verdict.** The central results are conditional theorems about a machine model. All 26 named Isa claims checked locally with only standard axioms. Lean’s kernel also replayed all 152 Isa modules. The text-level two-run and observer results are substantial. Two security-relevant statements in the documentation need narrowing. The secret-code filter can accept code that reaches a public exemption, and the byte-level definition of an idle suffix admits an actual jump. A separate, deliberately inconsistent signature illustrates why a memory witness alone cannot rule out vacuity. None of these examples refutes a Lean theorem or establishes a timing difference on a physical processor.

**Scope.** Source root `<repo>/notes/000015-processor-model` at repository HEAD `a9d52cd52f439085d5bcb306a8c318cd258878e9`. Every relative source path below is under this root, including `results/*.txt` for the author's records. Audit artifacts and the independent working copy are under `<audit_root>/megaswarm_wave2_applied/000015-processor-model/results/`. Paths to my examples and logs are relative to that directory. The source tree was left unchanged.

**Evidence.** I read `README.md`, `SOUNDNESS.md`, the Sail and test guides and the check scripts. I scanned the complete text of all 396 shipped Lean files (55,951 lines) for imports, declarations and trust markers, checked hashes against the copy, and examined the public claims, their definitions, proof paths and trust boundaries directly. [inventory.tsv](inventory.tsv) gives per-file hashes, line counts, theorem start lines, imports and marker counts. [markers.txt](markers.txt) gives individual hits. This was a whole-tree scan plus targeted semantic review. The ungenerated Sail models and 45 generated Arm decoder proof modules are outside this inventory. The full Sail refinement remains independently unverified here. The appendices include exact elaborated theorem types and axiom reports with source locations.

## 1. Concrete findings

### F1 · The secret-code check misses reachable exemptions

**Documentation gap and test limitation.** `SOUNDNESS.md:60–62` says `Program.forSecrets` refuses public code, custom micro-operations, weaker observers and jumps it cannot follow. In `lean/Isa/Sem.lean:25–48`, it only checks instructions marked by `reachFrom`. The traversal follows labels and memory symbols of kind `.code`. A direct x86 jump ends fall-through. A `.label (.data j)` target contributes no successor and is absent from the rejection conditions. Yet `Operand.target` accepts any label (`lean/Isa/Instr.lean:47–51`), and `jumpTarget` and `semS` execute the jump (`lean/Isa/X86/Scalar.lean:229–231,392`). The resolver rejects only a nonzero offset in this case (`lean/Isa/Lex.lean:102–114`, `lean/Isa/Text.lean:433–446`).

* [Reach.lean](Reach.lean) lines 6–43 prove `GuardAudit.loaded`, `accepted` and `executed`. In the text model, set the address of data symbol 0 to code address 2. This is allowed by `Loaded` (`lean/Isa/Run.lean:105–107`). The filter marks 0 and 1, accepts entry 0, and the actual three-step run executes 0, 1 and 2. The last instruction is an exempt eight-byte plain load. Its public mark suppresses the reload word (`lean/Isa/Observer.lean:14–20,49–50`). This first example uses overlapping symbol addresses.
* Lines 46–81 give a second example with **no data blocks**. A push stores 3, then a return transfers control to the public load at 3. The run visits PCs 0, 1, 2, 3. The source comment at `Sem.lean:40` explicitly excepts returns. The soundness guide omits that qualification. See `lean/Isa/X86/Scalar.lean:233–235,380,389–391` and `lean/Isa/Run.lean:62–81`.
* [Parse.lean](Parse.lean) lines 4–16 separately run the ordinary strict text parser on both examples and check equality of the parsed code and data to the formal examples. These are executable checks. The reachability and execution proofs themselves use explicit programs and the Lean kernel. [reach.log](reach.log) shows both booleans true for each example, confirming acceptance and exemption.

**Impact.** A positive filter result by itself does not certify that every executed instruction is nonexempt. These are text-model examples. Neither has been presented as an accepted ABI or link certificate. In particular, `lean/Isa/Link.lean:159–167` explicitly rejects a marked plain load when reload is requested. The symbolic executor has additional return checks (`lean/Isa/Sym/Exec.lean:600–604,636–649`). Reject unresolved control targets including data labels, and require a separate return-discipline proof or state it as a condition of using this filter.

### F2 · An idle suffix may contain control flow

**Partly disclosed.** `README.md:28,32,65` describes events as functions of public values. `lean/Isa/Bytes.lean:6–11` and `lean/sail/README.md:21` acknowledge exit-dependent closing “no-ops”. The actual `Image.Idle` predicate (`lean/Isa/Bytes.lean:48–49`) requires only zero access size and no leaked words. `Image.Valid` (51–57) permits a public prefix followed by such a suffix selected by the final PC. The exit may be a private output (`lean/Isa/Contract.lean:51–58,95–100`). There is no requirement here that the suffix decode as no-ops.

**Kernel-checked counterexample to full trace independence for arbitrary byte segments.** [Boundary.lean](Boundary.lean) lines 7–84 prove `Boundary.segment_valid` for the standard observer, base zero, no public inputs, no data or regions, and inputs [0] and [1]. Both start with identical memory, layout and public projection (90–95). The bytes are `60 00 00 b4 03 00 00 14`. The first word branches to 12 when X0 is zero. Otherwise execution reaches the unconditional jump at 4, which goes to 16. See `lean/Isa/A64/Decode.lean:55,60,340–348`, `lean/Isa/A64/Forms/Base.lean:167–169,176–178`, `lean/Isa/A64/Sem.lean:846–848,857–862` and `lean/Isa/Fetch.lean:13–27`.

| X0 | Required exit | Public prefix PCs | Idle suffix PCs | Steps |
|---|---:|---|---|---:|
| 0 | 12 | [0] | [] | 1 |
| 1 | 16 | [0] | [4] | 2 |

The extra event belongs to a jump. The printed result is `[some (12, [0]), some (16, [0, 4])]`. Lines 97–115 and 138–162 prove `no_common_length` and `no_common_trace` for these initial states and fixed zero undefined choices. This excludes the possibility of picking different witnesses with equal traces and the required postconditions. See [boundary.log](boundary.log).

**Scope.** `Image.SysV` and `Image.Aapcs` (59–84) also allow an exit-dependent suffix, but the ABI postcondition fixes the exit to the original return address. Equal return addresses and equal pointer lists fix the entire witnessed trace at a fixed base. The example concerns a segment with a deliberately private exit. `Isa.Link.follows` has the stronger `Quiet` restriction, which includes a decode check and permits second words of address formation (`lean/Isa/LinkSound.lean:249–251,600–623`). `Link.valid` exports the weaker `Image.Valid`. No claim that this example comes from `Link.valid` is needed or made. State the suffix condition literally and require public exits or a stronger trace theorem for full independence.

### F3 · A realizable image can have no legal calls

**Demonstrated vacuity of an instance.** `lean/Isa/Abi.lean:16–26,47–51` defaults `clears` to true, requiring MXCSR below 65536, and permits `mx := some 65536`, requiring equality to 65536. [Boundary.lean](Boundary.lean) lines 117–135 prove `no_pre` for all environments, programs and states and `empty_sysv` for the one-byte image `c3`, a real memory witness and the specification `fun _ _ _ => False`. The contradiction discharges the implication in `lean/Isa/Bytes.lean:59–70` before any execution obligation arises.

`SOUNDNESS.md:30` accurately claims only code/data coexistence. `lean/sail/README.md:23` leaves model-side instantiation to individual statements. `Isa.Witness.realizable_met` is about a segment satisfying the separate `realizable` check (`lean/Isa/Realizable.lean:22–30`, `RealizableSound.lean:74–77`), without requiring its input predicate. The separate `moderate` test (12–15) would reject this MXCSR value. It is absent from `Image.SysV`. This artificial example gives no evidence that any named routine has impossible premises. Attach a concrete legal-state witness, including the input predicate, placement and machine conditions, to each application.

## 2. Claim inventory and proof coverage

| Claim in the note | What the evidence supports |
|---|---|
| Shared small machine, unlisted instructions and arbitrary undefined results (`README.md:5–7,22–24,103–107`) | `lean/Isa/Word.lean:9`, `Instr.lean:53–58,71–96`, `Sem.lean:5–13`, `Run.lean:7–19,48–107` define a 64-bit word, a total byte memory, register function and PC. One optional contiguous access can load and store, and expressions read the old state. Failed decode, absent semantics or a failed requirement prevents a successful positive step. A successful contract quantifies over all time-indexed undefined-word choices. A zero-step segment is possible. `lean/Isa/Example.lean:11–19` illustrates extension via an explicit micro-operation. |
| Observer rules and monotonicity (`README.md:18,32–51,55–64`) | `lean/Isa/Instr.lean:60–69`, `Observer.lean:36–150` give 15 rules. Standard includes reload, prefetch, bitMask, accessMask, predicate, vectorMul, stringStore, division, urshr and dot. Optional rules are fmov, shiftCount, highHalves, pushed and branch. The implementation uses instruction lists, including selected integer vector products (37–42,75–78). `Isa.run_state` compares projected results including failure. `Isa.run_lessen` maps successful traces under list inclusion. `Valid.named`, `SysV.named` and `A64.Aapcs.named` require loaded code and a proof for every environment loading the observer-annotated text (`lean/Isa/Seen.lean:96–106,129–139,174–191`). |
| Segment results, access safety and executor soundness (`README.md:26–28,64`) | `lean/Isa/Contract.lean:71–112` fixes layout, precondition, input predicate, frame, safety, and a trace depending on the entire base function and public inputs. `Isa.Sym.check_sound` needs loading, success and valid uses (`lean/Isa/Sym/Sound.lean:333–339`, `EvalSound.lean:392–394`). `Fn.Pre` includes assertion and callee obligations (`lean/Isa/IR.lean:50–66,72,92–98`). Acceptance produces a conditional specification, with no completeness or satisfiability theorem implied. |
| Call checkers (`README.md:28,64`) | Both `Entry` results require loading, checker success, validity of **both** use lists and `WordSpec` (`lean/Isa/AbiJobsSound.lean:17–33`, `A64/AbiJobsSound.lean:17–33`). The latter quantifies over inputs, wired intermediates and status and demands both preconditions and the result specification (`lean/Isa/Abi.lean:267–270`). Checks impose positive multiples of 16 and enumerate stack residues (`AbiJobs.lean:40–58`, `A64/AbiJobs.lean:13–26`). |
| Two runs, clearing and branches (`README.md:65–67`) | `lean/Isa/AbiSound.lean:575–599`, `A64/AbiSound.lean:760–784` give common witnesses for two legal **text** calls with equal address lists in a fixed environment and arbitrary choices. Clearing additionally requires `clears`, equal initial register files and equal starting stack bytes, including the x86 return slot. It excludes RAX or X0. It establishes independence from buffer variation with those equalities. The final values need not be zero. Branch agreement additionally requires `Alone`, `forks`, and both returns `Outside`, including exclusion of the one-past symbol (`lean/Isa/Forks.lean:33–48`, `ForksSound.lean:68–72,115–132`). The README names only the branch-target restriction explicitly. |
| Text to bytes (`README.md:10–12,26,62`, `SOUNDNESS.md:11,64–70`) | The source of the proof is a parsed `Program`. `lean/Isa/Link.lean:82–93,134–179` checks rows and padding. `LinkSound.lean:465–469,492–498,558–570,620–623,727,760–816` requires linkage at **every** allowed base, observer agreement and inclusion, data equality, feasibility and the universal text theorem. ABI transfers also require the architecture tag. `Linked.ofParts` needs coverage, a length bound, alignment and every part check. `part_idle` gives mnemonic equality for a semantically empty checked row. `LinkHoles.lean:29–33,79–95` retains resolution premises. |
| Other exported mathematics (`lean/claims.txt:9–19`) | Word contracts follow from ABI computation, `onWords` and input normalization (`lean/Isa/Layer.lean:36–37`, `A64/Layer.lean:30–31`, `LayerSound.lean:109–112`, `A64/LayerSound.lean:107–110`). Both checks exclude aliasing and clearing. Relocation requires a checked relocation and external proof (`RelocSound.lean:291–295`). Merging requires both valid components and callee equalities and implications (`Sym/MergeSound.lean:281–285`). Relational execution quantifies over admitted callees (`Sym/RelSound.lean:359–362`). Public-node equality assumes two satisfying valuations agreeing on public inputs (`Sym/Taint.lean:107–110`). Operator preservation assumes alignment, builder and operand invariants (`Sym/ValueSound.lean:588–590`). |

### Sail claims and the quantifiers that matter

The following analysis uses the shipped proof sources and recorded theorem types. The author reports only the three standard axioms for the 28 names in `lean/sail/theorems.txt:1–8` (`results/sail-report-arm.txt:97–113`, `results/sail-report-x86.txt:70–80`). The comparison in [scan.log](scan.log) checks all 14 recorded SHA-256 entries and the sets of axiom lines. This is provenance evidence for those specific files. It cannot replace regeneration, compilation and replay of the complete dependency graph.

* **Decoder coverage** (`README.md:15,59`). The row counts evaluate locally to 80 legacy + 188 VEX + 149 EVEX = 417, and 322 Arm. See `lean/Isa/X86/Decode.lean:20–37` (also two special long NOP prefixes), `lean/Isa/A64/Decode.lean:16–338,346–348`. These are pattern counts. The statement about every executed instruction in other notes, except CPUID and the MIDR_EL1 read, needs coverage evidence from those programs. The generic implications do not quantify over that corpus. `lean/sail/SailArm/All.lean:54–72` connects forms with rows. `lean/sail/SailX86/All.lean:45–51` uses the stripped instruction and the decoded prefix. The x86 sample and row witnesses are discussed separately below.
* **One successful step** (`README.md:7,15,59`). Read `lean/sail/SailX86/Step.lean:15–52` and `lean/sail/SailArm/Step.lean:23–51`. After decoder success, refinement still assumes related states, executable matching code, features, a defined micro-operation, a successful model step and permission for its access. Arm also bounds the successor PC below 2^55. There exist new undefined choices, a model successor with the same event, and a successful Sail successor related to that model successor, preserving frame and system conditions. This is forward simulation with a chosen successor. It gives no converse for model faults or equality to every arbitrary successor.
* **Runs and logs** (`README.md:60`). `SailX86.Simulates` and `Walks` (`lean/sail/SailX86/Whole.lean:9–42`) and `SailArm.Follows` (`lean/sail/SailArm/Step.lean:99–106`) choose one stream **before** quantifying over successful runs from a given related pair. The x86 run must satisfy `Stays`. Arm bounds the final PC and requires per-event permissions, low instruction addresses and features. The choice composes with Isa contracts quantified over all streams. Arm compares the ordered physical byte spans (`SailArm/Relation.lean:224–234`). The x86 `due` predicate selects enabled masked store bytes, and `Tells` compares byte coverage while permitting different splitting, repeated accesses and reads within a store footprint (`SailX86/Step.lean:32–40`, `SailX86/Relation.lean:115–126`). “Same accesses” has this precise scope.
* **Calls and composition** (`README.md:61`, `lean/sail/README.md:19–25`). `SailX86.sysV` requires `.accessMask ∈ o`. `SailX86.valid` adds the correct architecture and a named exit. `SailArm.aapcs_on` takes `Image.Aapcs` and `valid_on` requires the Arm tag and a named exit. Unfolding their conclusions adds initial relation, hosting, feature and access assumptions for all signature-safe events, actual memory, preconditions, and separation of writable memory from code. Arm bounds the return or exit PC. See `lean/sail/SailX86/Closing.lean:12–18`, `Call.lean:10–61`, `lean/sail/SailArm/Calls.lean:11–58,94–109`. `ends` and `on_sail` instead take an all-choices execution property. The other `SailArm.simulates` concerns a checked text image and may take multiple Sail steps per text instruction (`SailArm/Program.lean:301`, `Step.lean:78–97`). `takes` and `carries` add row, injection or subprogram and feature coverage obligations (`SailArm/Ends.lean:95,121`).
* **Nonvacuity and signing.** The witness theorems require bit flags and, on x86, 16-bit MXCSR. The basic examples use a 4 MiB mapping with executable code in the lower 2 MiB and writable memory in the upper half. Hosted code must fit the lower half, including 14 extra bytes on x86 (`lean/sail/SailX86/Witness.lean:139`, `Closing.lean:18–22`, `lean/sail/SailArm/Witness2.lean:175,189`, `Calls.lean:109–115`). This does not instantiate arbitrary program layouts. The BTI and signing single steps use specific code and state conditions. In particular `Signs` includes successful signing and authentication equations (`SailArm/Relation.lean:218–221`, `Pac.lean:15,24,37`). `stock_signs` gives a specialized witness (`SignsStock.lean:51`). No general claim of cryptographic security of the signing primitive follows.

## 3. Assumptions and disclosure

| Boundary | Disclosure and effect |
|---|---|
| A1–A2, environment and memory | Explicit in `SOUNDNESS.md:18–19` and `lean/sail/README.md:37–46`. A single little-endian 64-bit user-mode core, extensions enabled, no competing writer, interrupts, signals, translation faults or debug interference, inert barriers and caches for functional semantics. Ordinary resident 4096-byte pages with required permissions and mapping restrictions. x86 code/data below 2^47, direction flag clear, 14 readable/executable trailing bytes for calls. Arm EL0, low code addresses, restrictions on tagging, profiling, timers, branch checking and signing. `Translates` is a substantive hypothesis about the actual Sail translator under stable settings, proved for a particular setup (`lean/sail/SailX86/Relation.lean:11–47,62–93`, `SailArm/Relation.lean:22–69,89–128,142–173`). |
| A3, T1–T2, reference models | Explicit in `SOUNDNESS.md:20,27–28`, `lean/sail/README.md:46–66`. Trust the pinned Sail models, translator, library, patches, log instrumentation, platform and relation. Hardware is assumed to vary only where the small model allows variation. Related x86 state covers RIP, GPRs, CF/ZF/SF/OF, MXCSR, masks, 32 vector registers and readable memory. Arm covers PC, X0–30, SP, NZCV, DIT, FPCR/FPSR, low 128 vector and low 16 predicate bits and readable memory (`SailX86/Relation.lean:89–113`, `SailArm/Relation.lean:168–214`). No equivalence of all processor state. |
| A4, T3, time | Explicit in `SOUNDNESS.md:21,29,58–62`. Events carry PC, address, size, store flag and selected words. Timing as a function of these events is **assumed**. Speculation, value-sensitive prefetch and unlisted operand effects fall outside the guarantee. The model does not check vendor lists or modes. Standard omits fmov and branch outcome. No cmov-condition rule, Zen loaded-word rule or automatic mnemonic rules for custom operations. Public exemption caveat F1 applies. No random oracle, ideal signature scheme, security parameter, adversary experiment or probabilistic advantage appears in the listed conclusions. |
| T4, statement definitions | Explicit in `SOUNDNESS.md:30,52–56`. See `lean/Isa/Abi.lean:29–107,228–249` and `A64/Abi.lean:16–89`, `A64/AbiCheck.lean:41`. Six/eight pointer bounds are checker conditions. The raw predicates do not validate argument counts. Buffers have fixed sizes, alignment and no-wrap restrictions and conditional aliasing. x86 saved locations are filtered by `lost`, and `k0` is constrained under `mx`. Arm ignores both fields. Calls require a fixed environment. The memory frame allows changes only on stack and output regions. F2 and F3 explain remaining limits. |
| T5, instruction and floating-point semantics | Explicit in `README.md:15–17`, `SOUNDNESS.md:3,31,45–50`, `lean/sail/README.md:27–35,57–66`. Patched masked VPSHUFB and six VEX load widths rely on local choices. The 15 VEX double rows (`lean/Isa/X86/Decode/Doubles.lean:6–36`) use restricted inputs and MXCSR (`X86/Vector.lean:493–502`). `lean/sail/X86Ext.lean:14–34` uses Float.Model add/sub/mul and a locally defined exact-integer fused product with normalization. Other inputs go to an opaque function. No complete IEEE, arbitrary rounding, or hardware proof. PF, AF, segments, x87, shadow stacks and other excluded state are outside the result. Wider SVE is tested, with low-lane refinement only, SVE2 assumed and VL128 needed for tbl, tbx and rdvl. The document lists unreached cntd and vector rev32. |
| T6, source text | Explicit in `SOUNDNESS.md:32,64–70`. Parsing and assembly are trusted for unlinked text. `lean/Isa/Text.lean:335–355,386–397,404–467` restricts syntax, handles public annotations and resolves symbols. The convenience constructors return an empty program on parse error. Check parsing success and the intended entry separately. Linking skips trap rows and some trailing bytes, permits limited padding, treats landing pads and PAC hints as no-ops here, and has separate barrier and relocation obligations. `Image.Runs` tests only the starting PC (`lean/Isa/Bytes.lean:45–46`). |
| T7, proof machinery | Explicit in `SOUNDNESS.md:33–41`. Trust Lean's kernel. The standard-axiom assertion concerns logical dependencies. Compiled metaprograms, search and tests do run. Alternative kernel replays are reported by the author. No independent con-leche or nanoda result is asserted here. |

### Trust-marker review

[scan.log](scan.log) counts raw text, including comments. There are zero literal `sorry`, `admit`, `sorryAx`, `mkSorry`, `axiom`, `native_decide`, `bv_decide`, `ofReduceBool`, `ofReduceNat`, `skipKernelTC` or `#print axioms` hits in the shipped Lean files. The Sail shell driver generates axiom queries (`lean/sail/check.sh:8–25`). My [Audit.lean](Audit.lean) emits its own.

* The one `axiomDecl` is real. `lean/Isa/Kernel/Eval.lean:86–104` checks environment-variable **presence**, so even setting `NISTP_DRAFT=0` would be wrong. I unset it. Ordinary evaluation adds a theorem declaration. `Kernelize.lean:136–145,465–503` tries bounded candidate definitions, constructs equality proofs and falls back to a copy. The attempted kernel checks have a five-second cancellation timer.
* Eight `opaque` occurrences include four declarations. `lean/Isa/LinkTest.lean:46–51` uses two worst choices backed by `Nonempty` and classical reasoning (`LinkHoles.lean:41–44`). `RelocExtract.lean:16–17` uses an opaque elaborator with `implemented_by`. `lean/sail/X86Ext.lean:24–27` is the platform fallback. Three occurrences are reducibility hints and one is a comment. The second implementation override, `lean/Isa/Found.lean:15–35`, separates existential success from evaluation of the search itself. See also `Kernel/Found.lean:5–24`.
* Of 55 `partial` hits, 54 are partial definitions. They occur in ABI inference, symbolic search/extraction, the kernel metaprograms, differential-test I/O and Sail tactic code. One is prose (`lean/Isa/Sym/Infer.lean:116`). The 86 `unsafe` and 65 `unsafeCast` token occurrences include quoting, extraction and executable proof construction (`lean/Isa/Kernel/Quote.lean:369–403`, `Kernel/Executor.lean:17–26,96–124`, `Kernel/Eval.lean:1043–1065`, `lean/sail/Compose/Core.lean:376`). The five `extern` hits are text-format strings. These token counts do not indicate additional theorem axioms. Check generated statement contents independently when they depend on compiled quotation.
* **Simplification checked.** [Simpler.lean](Simpler.lean) lines 5–15 reprove the exact type of `Isa.step_state` (`lean/Isa/Seen.lean:108–127`) by splitting fetch and effect and projecting away the event under the conditional. This shortens the proof and avoids the intermediate comparison to an empty observer. It uses `effect_seenBy`, with no appeal to `step_state`, and reports only `propext` and `Quot.sound`. No change to the source was made.

## 4. Empirical claims and checks on the evidence

**How to read “none differs”.** `README.md:16,69–84` summarizes the comparisons. The documentation discloses the main exclusions at `test/README.md:5–17` and `SOUNDNESS.md:45–50`. They matter even for the processors with the most coverage. `lean/Isa/X86/DiffTest.lean:65–70,98–114` and `lean/Isa/A64/DiffTest.lean:29–34,66–82` skip absent instructions, give an unmodelled entry no differences, and count some model-only failures separately as stricter. The x86 exception for a sole stricter result tests for a mask or `ldmxcsr` in the text. The Arm driver separates any sole stricter result. They count forms where every processor run faults. Zero counted differences is compatible with many cases having no successful state comparison. This agrees with a one-way claim about successful model steps.

| Claim | What the stored runs establish |
|---|---|
| About 41,800 x86 forms on eight processors | `results/processors.txt:12–19,29–34,62–110` reports Ice Lake, Sapphire, Emerald, Granite, Zen 4 and Zen 5 running 1,907 + 43,853 forms. Removing 4,001 without a meaning leaves 41,759 candidates. On Ice Lake lines 31–33 report 44 + 2,040 model-only failures and list forms with no state compared. Cascade Lake ran 43,858 and Zen 3 ran 19,282. |
| About 5,650 Arm forms on four processors | `results/processors.txt:112–118,130–164` gives 4,834 base forms on V2 and the 0xd41 VM, 4,831 on V1 and 4,777 on N1. SVE adds 828 on V2 and 779 on V1. V2 includes four base and five SVE forms with no meaning and 91 + 597 model-only failures. QEMU with 256-bit SVE2 differs on an `ld1` upper-lane case (`results/emulators.txt:10–20`). The record reports V1 clearing those lanes as in the model. The test harness allows that known difference (`check.sh:30`). |
| Assembly and decoder checks | `results/processors.txt:20–27,118–128` gives 1,910 + 1,973 = 3,883 GNU as comparisons and 21,864 + 5,290 = 27,154 decoder-parser comparisons. The latter lists also record 23,823 and 365 unread entries and two x86 and four Arm rows unreached by those forms. These lists differ from the row-witness sample below. |
| Comparisons on bytes | `results/bytes.txt:10–35,36–48,50–61` supports the reported maxima of 85,727 + 21,057 = 106,784 and 201,465 + 3,860 = 205,325 compared encodings, summing sweep and used counts. They cover limited state including the low 128 vector bits. There are model stops and out-of-range targets. The s2n-bignum comparisons total 20,931 + 4,971 + 3,821 + 7,424 = 37,147. Four `vpternlog` encodings (nine cases) are recorded as differences attributed to the driver giving no result. No independent driver replay here. |
| Mutation tests | `results/mutants.txt:369–371` reports all 360 seeded faults seen. Separately, `results/sail-mutants-arm.txt:1–158` and `results/sail-mutants-x86.txt:1–222` contain 154 + 210 refusals and 4 + 12 limits. This matches `SOUNDNESS.md:28`. As `lean/sail/README.md:68–70` explains, refusal shows dependence on changed code. Reaching a limit is inconclusive. Neither outcome proves the modified statement false. |

**A documentation detail about controls.** `test/README.md:12` says each changed form has to differ. The actual criterion at `test/run.sh:29–33` is `20 × unseen ≤ number of DIFF lines`. The script also counts NOT MODELLED, ABSENT and ONLY FAULTS entries as seen for this purpose. Examples of undetected changes appear at `results/processors.txt:34–59,164–177`. This detail concerns the changed-form control alone. It leaves the separate 360-mutant count intact.

**x86 sample.** `lean/sail/README.md:23` gives 1,990 encodings. The fixed file contains 1,993 rows and 1,992 distinct hex strings. Lines 1563 and 1892 of `lean/sail/SailX86/encodings.txt` both read `48f7d2 notq %rdx`. The number in the guide is consistent with rounding. The exact theorem in `lean/sail/SailX86/Encodings.lean:6–10` states an all-rows test and a lower bound of 1,500 **list entries**. It imposes no distinctness condition. `reads` checks for a defined effect and a whole-length decode after normalizing labels, relative/symbolic addresses, the public flag and the VEX/EVEX flags. `rows_hit` checks a list of witnesses zipped with the rows, using row-specific matching and a defined effect (`lean/sail/SailX86/Reads.lean:8–18,21–42`). It does not assert that the full decoder uniquely selected each row. My [ReadCheck.lean](ReadCheck.lean) reuses the parser, resolver, `reads` and `hits` on the actual file. All sample and row checks returned true in executable Lean. This supplies a local computation only.

**Other checks.** `lean/Isa/ObserverTest.lean:54–69` checks a shown and hidden case for each rule and enumerates the rule type. Its secret-code example checks individual instructions. F1 exercises control flow across instructions. Lines 70–71 check the S-box inverse on all 256 byte values and three stated lookup values. Those are finite functional checks. The observer measurements attributed to another note at `README.md:51`, external project comparisons at lines 97–99 and the downstream programs' coverage and security claims are outside this source audit.

## 5. Local verification and reproduction

The commands below use the existing audit directory. For a fresh run, copy the source’s `lean` folder, the checker copy, the audit scripts and the audit examples into a new output directory. Set `OUT` to that directory. The main project and the nested Sail project have separate Lake configurations. I built only in the copy, with the draft mode variable absent. [environment.txt](environment.txt) records the toolchain. [build.log](build.log) and [build.status](build.status) record the main build.

```bash
export NOTE=<repo>/notes/000015-processor-model
export OUT=<audit_root>/megaswarm_wave2_applied/000015-processor-model/results
unset NISTP_DRAFT
cd "$OUT"
python3 -B scan.py
cd "$OUT/lean"
LEAN_NUM_THREADS=5 lake build
lake env lean ../Audit.lean > ../axioms.log
lake env lean ../Boundary.lean
mkdir -p ../extra/SailX86
lake env lean -R .. -o ../extra/Reach.olean ../Reach.lean
LEAN_PATH="$OUT/extra" lake env lean ../Parse.lean
lake env lean ../Simpler.lean
lake env lean -R sail -o ../extra/SailX86/Reads.olean sail/SailX86/Reads.lean
LEAN_PATH="$OUT/extra" lake env lean --run ../ReadCheck.lean
cd "$OUT"
bash complete.sh
python3 -B validate.py
(cd "$NOTE" && python3 -B ../../tools/check/record.py check processors emulators bytes mutants)
(cd "$OUT/lean/sail" && lake build)
```

* **Isa.** The main build returned 0. All 152 Isa modules have compiled output. [Audit.lean](Audit.lean) ran successfully and [validate.py](validate.py) checked the name set and axiom results in [axioms.log](axioms.log). [scan.py](scan.py) expands the two witness wildcards in `lean/claims.txt:18–19`. The public list has 26 claims and 16 witnesses. Three extra bridge lemmas were checked. The parser checks in [Parse.lean](Parse.lean) used four successful `#guard` assertions. See [parse.log](parse.log).
* **Project audit.** The original repository checker failed before scanning at `../../tools/lean/note.py:11` with `ValueError: current limit exceeds maximum limit` on Darwin ([repo-check.log](repo-check.log)). I disabled just that stack-limit adjustment in a private copy ([checker.diff](checker.diff)). The copied checker passed `audit basis lock` from the copied Lean root with `JOBS=3 XDG_CACHE_HOME="$OUT/cache" LEAN_NUM_THREADS=3 python3 -B ../checker/check.py audit basis lock`. The allowed opaque entries are listed at `lean/basis.txt:12–13`. The lock covers the 42 manifest statements. I then ran `TMPDIR="$OUT" bash replay.sh` with a new directory for replay markers ([replay.sh](replay.sh)). The same Lean kernel rechecked all 152 modules after the planted controls passed ([replay.log](replay.log)). This replay excludes the external libraries. The tool's module-wide count includes generated declarations. It is a different count from hand-written named claims.
* **Drivers.** [verify.sh](verify.sh) and [verify.log](verify.log) show the initial direct checks. Eight of nine `lean/tools/*.lean` files passed unconditionally. `Reached.lean:7–16` executes at elaboration and reads form lists from two environment variables. Without them it fails. An incomplete list also triggers coverage errors. [complete.sh](complete.sh) and [smoke.py](smoke.py) supplied both lists, including reduced generated x86 candidates and a masked `vpexpandq` form (`lean/Isa/X86/Vector.lean:783`). This ran successfully, with empty [complete.log](complete.log) and [exit status 0](complete.status). It checks mnemonic reachability under these inputs. The Linux harness at `test/run.sh:9–17,53–54` uses assembler-filtered forms. My extra candidates have no such guarantee.
* **Stored records.** The read-only record check passed for all four records. It ties them to their listed inputs. It cannot establish the outcome of a fresh hardware run. `check.sh:22–31,33–41` and `REQUIREMENTS.md:3,20–33` separate the Linux signal-frame tests, QEMU, alternate kernels, seeded mutations and optional Sail stages. I did not run the entire Linux suite, the other kernels or the physical, emulator or mutant campaigns on this Darwin arm64 host.
* **Sail.** The final command above returned 1. The local dependencies under `.lake/models` are absent (`lean/sail/lakefile.toml:10–21`). The generation workflow needs Nix or dune, neither available, and external model sources. See `lean/sail/models.sh:5–11,17–26`, `lean/sail/decoders.py:7,49–60`, `lean/sail/SailArm/All.lean:1–45` and `lean/sail/README.md:72–85`. Standalone checks of `Compose/Core.lean`, `Compose/Met.lean` and `SailX86/Reads.lean` succeeded ([extra.sh](extra.sh), [extra.log](extra.log)). Two direct attempts at `SailX86/Encodings.lean` terminated with status 143 ([first](extra.status), [retry](retry.status)). No Lean rejection of those theorems was observed. An exploratory `#eval` of the generated literal in [CheckSample.lean](CheckSample.lean) produced a compiler IR error, `unknown join point 'block_0'` ([sample.log](sample.log)). [ReadCheck.lean](ReadCheck.lean) avoids compiling that literal by reading the file at runtime. **None of the 28 named Sail proof results below is counted as independently kernel-verified.**

### Selected command output

**Platform and tool versions** ([environment.txt](environment.txt))

```text
Darwin arm64
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
```

**Lake build** ([build.log](build.log))

```text
✔ [353/357] Built Isa.LinkTest (3.7s)
✔ [355/357] Built Isa.LinkKernel (15s)
✔ [356/357] Built Isa.LinkFast (6.6s)
Build completed successfully (357 jobs).
```

**Text scan and record cross-checks** ([scan.log](scan.log))

```text
Source / copy SHA256 identical for 396 files {('Isa', 'files'): 152, ('Isa', 'lines'): 33103, ('sail', 'files'): 235, ('sail', 'lines'): 22514, ('tools', 'files'): 9, ('tools', 'lines'): 334}
Raw text occurrences including comments: {'sorry': 0, 'admit': 0, 'sorryAx': 0, 'mkSorry': 0, 'axiom': 0, 'axiomDecl': 1, 'native_decide': 0, 'bv_decide': 0, 'ofReduceBool': 0, 'ofReduceNat': 0, 'skipKernelTC': 0, 'opaque': 8, 'partial': 55, 'unsafe': 86, 'implemented_by': 2, 'extern': 5, 'unsafeCast': 65, 'NISTP_DRAFT': 2, 'run_tac': 0, '#print axioms': 0}
42 Isa named incl. witnesses, 28 Sail
arm 6 recorded file hashes match; 17 recorded axiom lines match manifest and allowed set
arm mutants {'refused': 154, 'limit': 4}
x86 8 recorded file hashes match; 11 recorded axiom lines match manifest and allowed set
x86 mutants {'refused': 210, 'limit': 12}
Absent generated Arm decoder imports: 45
```

**Independent name, artifact and sample checks** ([validate.log](validate.log))

```text
Isa .olean files present: 152
Verified #print axioms for 26 claims, 16 witnesses, 3 helpers
Axiom sets: {'propext, Quot.sound': 20, 'propext, Classical.choice, Quot.sound': 22, 'propext': 2, '': 1}
Encoding rows: 1993 distinct byte strings: 1992
duplicate: [1563, 1892] ['48f7d2 notq %rdx', '48f7d2 notq %rdx']
Source and build path: <repo>/notes/000015-processor-model <audit_root>/megaswarm_wave2_applied/000015-processor-model/results/lean
```

**Repository checks on Darwin** ([darwin-check.log](darwin-check.log))

```text
ld64.lld: warning: directory not found for option -L/usr/local/lib
PASS audit: 152 modules, 25057 theorems; listed: 2 proof opaque, 3 statement opaque
PASS basis: listed: 91 statement count
PASS lock: 42 statements, 7738 lines of definitions under them
```

**Lean kernel replay** ([replay.log](replay.log))

```text
ld64.lld: warning: directory not found for option -L/usr/local/lib
PASS replay: 152 modules
```

**Text filter examples** ([reach.log](reach.log))

```text
'GuardAudit.loaded' depends on axioms: [propext, Quot.sound]
'GuardAudit.accepted' depends on axioms: [propext, Quot.sound]
'GuardAudit.executed' depends on axioms: [propext, Quot.sound]
(true,
 true,
 some (0x0000000000000003#64,
  [(0x0000000000000000#64, 0, []), (0x0000000000000001#64, 0, []), (0x0000000000000002#64, 8, [])]))
'GuardAudit.loaded2' depends on axioms: [propext, Quot.sound]
'GuardAudit.accepted2' depends on axioms: [propext, Quot.sound]
'GuardAudit.executed2' depends on axioms: [propext, Quot.sound]
(true,
 true,
 some (0x0000000000000004#64,
  [(0x0000000000000000#64, 0, []),
   (0x0000000000000001#64, 8, []),
   (0x0000000000000002#64, 8, []),
   (0x0000000000000003#64, 8, [])]))
```

**Byte segment and impossible call** ([boundary.log](boundary.log))

```text
'Boundary.segment_valid' depends on axioms: [propext, Quot.sound]
'Boundary.actual_runs' depends on axioms: [propext, Quot.sound]
[some (12, [0]), some (16, [0, 4])]
'Boundary.inputs' depends on axioms: [propext, Quot.sound]
'Boundary.no_common_length' depends on axioms: [propext, Quot.sound]
'Boundary.empty_sysv' depends on axioms: [propext, Quot.sound]
'Boundary.no_common_trace' depends on axioms: [propext, Quot.sound]
```

**Shorter proof** ([simpler.log](simpler.log))

```text
'direct_step_state' depends on axioms: [propext, Quot.sound]
```

**Runtime sample size, all-rows condition, legacy, VEX and EVEX hits** ([readcheck.log](readcheck.log))

```text
(1993, true, true, true, true)
```

**Record verification** ([record.log](record.log))

```text
results/bytes.txt holds
results/emulators.txt holds
results/mutants.txt holds
results/processors.txt holds
COUNT 4 records
status=0
```

**Nested Sail project build** ([sail-build.log](sail-build.log))

```text
nix-build missing
dune missing
error: x86: package directory not found: <audit_root>/megaswarm_wave2_applied/000015-processor-model/results/lean/sail/.lake/models/x86
lake build status=1
```

## Appendix A · Exact Isa signatures and logical dependencies

These are local Lean 4.34.1 `#check` and `#print axioms` outputs, with source location comments added. Propositions retain their original defined predicates. Section 2 explains what those predicates require. Entries follow `lean/claims.txt:1–19`, then three helpers. The last two tuples are decoder counts and observer counts. [locations.txt](locations.txt) is the source index.

```text
-- lean/Isa/Seen.lean:130
Isa.run_state (o o' : Isa.Core.Observer) (env : Isa.Core.Env) (n : Nat) (u : Nat → Isa.Core.Loc → Isa.W)
  (s : Isa.Core.State) :
  Option.map (fun x => x.fst) (Isa.Core.run (Isa.Core.Env.seenBy o env) n u s) =
    Option.map (fun x => x.fst) (Isa.Core.run (Isa.Core.Env.seenBy o' env) n u s)
'Isa.run_state' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Seen.lean:96
Isa.run_lessen {o o' : Isa.Core.Observer} (h : o' ⊆ o) {env : Isa.Core.Env} {n : Nat} {u : Nat → Isa.Core.Loc → Isa.W}
  {s s' : Isa.Core.State} {es : List Isa.Core.Event} :
  Isa.Core.run (Isa.Core.Env.seenBy o env) n u s = Option.some (s', es) →
    Isa.Core.run (Isa.Core.Env.seenBy o' env) n u s = Option.some (s', List.map (Isa.lessen env o o') es)
'Isa.run_lessen' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Seen.lean:176
Isa.Valid.named {o o' : Isa.Core.Observer} (h : o' ⊆ o) {p : Isa.Core.Program} {c : Isa.Contract}
  {f : List Isa.W → List Isa.W} {P : List Isa.W → Prop}
  (v :
    ∀ (env : Isa.Core.Env),
      Isa.Core.Loaded env (Isa.Core.Program.seenBy o p) → Isa.Valid env (Isa.Core.Program.seenBy o p) c f P)
  {env : Isa.Core.Env} (l : Isa.Core.Loaded env p) : Isa.Valid (Isa.Core.Env.seenBy o' env) p c f P
'Isa.Valid.named' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Seen.lean:183
Isa.SysV.named {o o' : Isa.Core.Observer} (h : o' ⊆ o) {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop}
  (v :
    ∀ (env : Isa.Core.Env),
      Isa.Core.Loaded env (Isa.Core.Program.seenBy o p) → Isa.SysV env (Isa.Core.Program.seenBy o p) g spec)
  {env : Isa.Core.Env} (l : Isa.Core.Loaded env p) : Isa.SysV (Isa.Core.Env.seenBy o' env) p g spec
'Isa.SysV.named' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Seen.lean:188
Isa.A64.Aapcs.named {o o' : Isa.Core.Observer} (h : o' ⊆ o) {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop}
  (v :
    ∀ (env : Isa.Core.Env),
      Isa.Core.Loaded env (Isa.Core.Program.seenBy o p) → Isa.A64.Aapcs env (Isa.Core.Program.seenBy o p) g spec)
  {env : Isa.Core.Env} (l : Isa.Core.Loaded env p) : Isa.A64.Aapcs (Isa.Core.Env.seenBy o' env) p g spec
'Isa.A64.Aapcs.named' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Sym/Sound.lean:336
Isa.Sym.check_sound {env : Isa.Core.Env} {p : Isa.Core.Program} {j : Isa.Sym.Job} {c : Isa.Contract} {fn : Isa.Fn}
  {F : Isa.Calls} (hl : Isa.Core.Loaded env p) (h : Isa.Sym.check p j = Option.some (c, fn))
  (hu : ∀ (u : Isa.Sym.Use), u ∈ j.uses → Isa.Sym.Use.Valid env p F u) :
  Isa.Valid env p c (Isa.Fn.eval F fn) (Isa.Fn.Pre F fn)
'Isa.Sym.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/AbiJobsSound.lean:19
Isa.Entry.sysV {env : Isa.Core.Env} {p : Isa.Core.Program} {e : Isa.Entry} {f1 f2 : Isa.Fn} {w : Isa.Wiring}
  {F : Isa.Calls} {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop}
  (hl : Isa.Core.Loaded env p) (h : Isa.Entry.check p e f1 f2 w = Bool.true)
  (h1 : ∀ (u : Isa.Sym.Use), u ∈ e.first.uses → Isa.Sym.Use.Valid env p F u)
  (h2 : ∀ (u : Isa.Sym.Use), u ∈ e.second.uses → Isa.Sym.Use.Valid env p F u)
  (hw : Isa.WordSpec w (Isa.Fn.eval F f1) (Isa.Fn.eval F f2) (Isa.Fn.Pre F f1) (Isa.Fn.Pre F f2) spec) :
  Isa.SysV env p e.sig spec
'Isa.Entry.sysV' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/A64/AbiJobsSound.lean:19
Isa.A64.Entry.aapcs {env : Isa.Core.Env} {p : Isa.Core.Program} {e : Isa.Entry} {f1 f2 : Isa.Fn} {w : Isa.Wiring}
  {F : Isa.Calls} {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop}
  (hl : Isa.Core.Loaded env p) (h : Isa.A64.check p e f1 f2 w = Bool.true)
  (h1 : ∀ (u : Isa.Sym.Use), u ∈ e.first.uses → Isa.Sym.Use.Valid env p F u)
  (h2 : ∀ (u : Isa.Sym.Use), u ∈ e.second.uses → Isa.Sym.Use.Valid env p F u)
  (hw : Isa.WordSpec w (Isa.Fn.eval F f1) (Isa.Fn.eval F f2) (Isa.Fn.Pre F f1) (Isa.Fn.Pre F f2) spec) :
  Isa.A64.Aapcs env p e.sig spec
'Isa.A64.Entry.aapcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkSound.lean:620
Isa.Link.follows {I : Isa.Image} {base : Isa.W} {o : Isa.Core.Observer} {p : Isa.Core.Program}
  (L : Isa.Link.Linked p I o base) {env : Isa.Core.Env} (ld : Isa.Core.Loaded env p)
  (sy : env.sym = (I.symbols base).sym) :
  ∃ Φ,
    (∀ (e : Isa.Core.Event) (r : Isa.W) (e' : Isa.Core.Event), e' ∈ Φ e r → Isa.Link.Quiet I base e') ∧
      ∀ (u' : Nat → Isa.Core.Loc → Isa.W) (s : Isa.Core.State),
        I.In base s.mem →
          ∃ u,
            ∀ (n : Nat) (s' : Isa.Core.State) (es : List Isa.Core.Event),
              Isa.Core.run (Isa.Core.Env.seenBy o env) n u s = Option.some (s', es) →
                (∀ (e : Isa.Core.Event),
                    e ∈ es →
                      Isa.Link.Misses I base e ∧ ∃ k, k < p.code.length ∧ e.rip = env.sym (Isa.Core.Sym.code k)) →
                  Isa.runM I.fetch o (Isa.Link.expand Φ es s'.rip).length u' s =
                      Option.some (s', Isa.Link.expand Φ es s'.rip) ∧
                    ∀ (e : Isa.Core.Event), e ∈ es → I.Runs base e
'Isa.Link.follows' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkSound.lean:765
Isa.Link.valid {I : Isa.Image} {o : Isa.Core.Observer} {al : Isa.W → Prop} {p : Isa.Core.Program}
  {o' : Isa.Core.Observer} (sees : ∀ (x : Isa.Core.Instr), x ∈ p.code → x.sees = o) (sub : o' ⊆ o)
  (dat : List.map (fun x => x.snd) I.data = p.data) (can : I.Possible al)
  (L : ∀ (base : Isa.W), I.At al base → Isa.Link.Linked p I o' base) {c : Isa.Contract} {f : List Isa.W → List Isa.W}
  {P : List Isa.W → Prop} (v : ∀ (env : Isa.Core.Env), Isa.Core.Loaded env p → Isa.Valid env p c f P) :
  I.Valid al o' c f P
'Isa.Link.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkSound.lean:789
Isa.Link.sysV {I : Isa.Image} {o : Isa.Core.Observer} {al : Isa.W → Prop} {p : Isa.Core.Program}
  {o' : Isa.Core.Observer} (sees : ∀ (x : Isa.Core.Instr), x ∈ p.code → x.sees = o) (sub : o' ⊆ o)
  (dat : List.map (fun x => x.snd) I.data = p.data) (can : I.Possible al)
  (L : ∀ (base : Isa.W), I.At al base → Isa.Link.Linked p I o' base) {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (x86 : I.a64 = Bool.false)
  (v : ∀ (env : Isa.Core.Env), Isa.Core.Loaded env p → Isa.SysV env p g spec) : I.SysV al o' g spec
'Isa.Link.sysV' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkSound.lean:806
Isa.Link.aapcs {I : Isa.Image} {o : Isa.Core.Observer} {al : Isa.W → Prop} {p : Isa.Core.Program}
  {o' : Isa.Core.Observer} (sees : ∀ (x : Isa.Core.Instr), x ∈ p.code → x.sees = o) (sub : o' ⊆ o)
  (dat : List.map (fun x => x.snd) I.data = p.data) (can : I.Possible al)
  (L : ∀ (base : Isa.W), I.At al base → Isa.Link.Linked p I o' base) {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (a64 : I.a64 = Bool.true)
  (v : ∀ (env : Isa.Core.Env), Isa.Core.Loaded env p → Isa.A64.Aapcs env p g spec) : I.Aapcs al o' g spec
'Isa.Link.aapcs' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/AbiSound.lean:575
Isa.SysV.two_runs {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.SysV env p g spec)
  {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W) (hs : Isa.Sig.Pre env p g s) (ht : Isa.Sig.Pre env p g t)
  (ha : g.addrs s.reg = g.addrs t.reg) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧ g.Post s s' ∧ g.Post t t'
'Isa.SysV.two_runs' depends on axioms: [propext, Quot.sound]
-- lean/Isa/AbiSound.lean:587
Isa.SysV.nothing_left {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.SysV env p g spec)
  (hg : g.clears = Bool.true) {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W) (hs : Isa.Sig.Pre env p g s)
  (ht : Isa.Sig.Pre env p g t) (hr : s.reg = t.reg)
  (hm : s.mem.bytes (g.floor s.reg) (g.stack + 8) = t.mem.bytes (g.floor s.reg) (g.stack + 8)) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧
        g.Post s s' ∧
          g.Post t t' ∧
            (∀ (l : Isa.Core.Loc), l ≠ Isa.X86.rax → s'.reg l = t'.reg l) ∧
              s'.mem.bytes (g.floor s.reg) g.stack = t'.mem.bytes (g.floor s.reg) g.stack
'Isa.SysV.nothing_left' depends on axioms: [propext, Quot.sound]
-- lean/Isa/A64/AbiSound.lean:760
Isa.A64.Aapcs.two_runs {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.A64.Aapcs env p g spec)
  {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W) (hs : Isa.A64.Pre env p g s) (ht : Isa.A64.Pre env p g t)
  (ha : Isa.A64.addrs g s.reg = Isa.A64.addrs g t.reg) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧ Isa.A64.Post g s s' ∧ Isa.A64.Post g t t'
'Isa.A64.Aapcs.two_runs' depends on axioms: [propext, Quot.sound]
-- lean/Isa/A64/AbiSound.lean:772
Isa.A64.Aapcs.nothing_left {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.A64.Aapcs env p g spec)
  (hg : g.clears = Bool.true) {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W) (hs : Isa.A64.Pre env p g s)
  (ht : Isa.A64.Pre env p g t) (hr : s.reg = t.reg)
  (hm : s.mem.bytes (Isa.A64.floor g s.reg) g.stack = t.mem.bytes (Isa.A64.floor g s.reg) g.stack) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧
        Isa.A64.Post g s s' ∧
          Isa.A64.Post g t t' ∧
            (∀ (l : Isa.Core.Loc), l ≠ Isa.A64.ret → s'.reg l = t'.reg l) ∧
              s'.mem.bytes (Isa.A64.floor g s.reg) g.stack = t'.mem.bytes (Isa.A64.floor g s.reg) g.stack
'Isa.A64.Aapcs.nothing_left' depends on axioms: [propext, Quot.sound]
-- lean/Isa/ForksSound.lean:70
Isa.ways_eq {env : Isa.Core.Env} {p : Isa.Core.Program} (a : Isa.Alone env p) (f : Isa.forks p = Bool.true) (n : Nat)
  {u v : Nat → Isa.Core.Loc → Isa.W} {s t s' t' : Isa.Core.State} {tr : List Isa.Core.Event} :
  Isa.Core.run env n u s = Option.some (s', tr) →
    Isa.Core.run env n v t = Option.some (t', tr) →
      Isa.Outside env p s'.rip → Isa.Outside env p t'.rip → Isa.ways env n u s = Isa.ways env n v t
'Isa.ways_eq' depends on axioms: [propext, Quot.sound]
-- lean/Isa/ForksSound.lean:117
Isa.SysV.same_ways {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.SysV env p g spec)
  (a : Isa.Alone env p) (f : Isa.forks p = Bool.true) {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W)
  (hs : Isa.Sig.Pre env p g s) (ht : Isa.Sig.Pre env p g t) (ha : g.addrs s.reg = g.addrs t.reg)
  (os : Isa.Outside env p (s.mem.word (s.reg Isa.X86.rsp) 8 0))
  (ot : Isa.Outside env p (t.mem.word (t.reg Isa.X86.rsp) 8 0)) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧
        g.Post s s' ∧ g.Post t t' ∧ Isa.ways env n u s = Isa.ways env n v t
'Isa.SysV.same_ways' depends on axioms: [propext, Quot.sound]
-- lean/Isa/ForksSound.lean:126
Isa.A64.Aapcs.same_ways {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (h : Isa.A64.Aapcs env p g spec)
  (a : Isa.Alone env p) (f : Isa.forks p = Bool.true) {s t : Isa.Core.State} (u v : Nat → Isa.Core.Loc → Isa.W)
  (hs : Isa.A64.Pre env p g s) (ht : Isa.A64.Pre env p g t) (ha : Isa.A64.addrs g s.reg = Isa.A64.addrs g t.reg)
  (os : Isa.Outside env p (s.reg Isa.A64.link)) (ot : Isa.Outside env p (t.reg Isa.A64.link)) :
  ∃ n s' t' tr,
    Isa.Core.run env n u s = Option.some (s', tr) ∧
      Isa.Core.run env n v t = Option.some (t', tr) ∧
        Isa.A64.Post g s s' ∧ Isa.A64.Post g t t' ∧ Isa.ways env n u s = Isa.ways env n v t
'Isa.A64.Aapcs.same_ways' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LayerSound.lean:109
Isa.SysV.valid {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig} {status : Bool} {f : List Isa.W → List Isa.W}
  (h : Isa.SysV env p g (Isa.Computes status f)) (hg : g.onWords = Bool.true)
  (hf :
    ∀ (x : List Isa.W),
      f (List.map (fun x_1 => x.getD x_1 0) (List.range (g.places p.data.length Bool.false).length)) = f x) :
  Isa.Valid env p (g.contract p.data.length status)
    (fun x => f (List.take (g.places p.data.length Bool.false).length x)) fun x => True
'Isa.SysV.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/A64/LayerSound.lean:107
Isa.A64.Aapcs.valid {env : Isa.Core.Env} {p : Isa.Core.Program} {g : Isa.Sig} {status : Bool}
  {f : List Isa.W → List Isa.W} {top : Nat} (h : Isa.A64.Aapcs env p g (Isa.Computes status f))
  (hg : Isa.A64.onWords g = Bool.true)
  (hf :
    ∀ (x : List Isa.W),
      f (List.map (fun x_1 => x.getD x_1 0) (List.range (g.places p.data.length Bool.false).length)) = f x) :
  Isa.Valid env p (Isa.A64.contract g p.data.length status top)
    (fun x => f (List.take (g.places p.data.length Bool.false).length x)) fun x => True
'Isa.A64.Aapcs.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/RelocSound.lean:291
Isa.Extern.use {env : Isa.Core.Env} {p P : Isa.Core.Program} {L : Isa.Reloc} {c c' : Isa.Contract} {F : Isa.Calls}
  {f k n : Nat} (hl : Isa.Core.Loaded env P) (h : L.ok p P = Bool.true) (hc : c' = L.contract c)
  (hv : Isa.Extern p c k F f) : Isa.Sym.Use.Valid env P F { f := f, c := c', nArg := k, nOut := n }
'Isa.Extern.use' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/Sym/MergeSound.lean:281
Isa.Sym.joinOk_valid {ca cb c : Isa.Contract} {A B T E M : Isa.Fn} {t e : Nat} {F : Isa.Calls} {env : Isa.Core.Env}
  {p : Isa.Core.Program} (h : Isa.Sym.joinOk ca cb c A B T E M t e = Bool.true)
  (ht : (∀ (x : List Isa.W), F.fn t x = Isa.Fn.eval F T x) ∧ ∀ (x : List Isa.W), F.pre t x → Isa.Fn.Pre F T x)
  (he : (∀ (x : List Isa.W), F.fn e x = Isa.Fn.eval F E x) ∧ ∀ (x : List Isa.W), F.pre e x → Isa.Fn.Pre F E x)
  (va : Isa.Valid env p ca (Isa.Fn.eval F A) (Isa.Fn.Pre F A))
  (vb : Isa.Valid env p cb (Isa.Fn.eval F B) (Isa.Fn.Pre F B)) : Isa.Valid env p c (Isa.Fn.eval F M) (Isa.Fn.Pre F M)
'Isa.Sym.joinOk_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/Sym/RelSound.lean:359
Isa.Sym.checkR_sound {env : Isa.Core.Env} {p : Isa.Core.Program} {j : Isa.Sym.Job} {c : Isa.Contract} {fn : Isa.Fn}
  {F : Isa.Calls} {rel : List Nat} {R : Nat → List Isa.W → List Isa.W → Prop} (hl : Isa.Core.Loaded env p)
  (h : Isa.Sym.checkR p j rel = Option.some (c, fn)) (A : Isa.Sym.Admits F rel R F)
  (hu :
    ∀ (u : Isa.Sym.Use),
      u ∈ j.uses → if u.f ∈ rel then Isa.Sym.Use.ValidR env p F R u else Isa.Sym.Use.Valid env p F u) :
  Isa.ValidR env p c (fun x => ∀ (F' : Isa.Calls), Isa.Sym.Admits F rel R F' → Isa.Fn.Pre F' fn x) fun x y =>
    ∃ F', Isa.Sym.Admits F rel R F' ∧ y = Isa.Fn.eval F' fn x
'Isa.Sym.checkR_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/Sym/Taint.lean:107
Isa.Sym.pubNodes_sound {F : Isa.Calls} {σ τ : Nat → Isa.W} {nIn : Nat} {pub : List Nat} {body : List Isa.Stmt}
  (hσ : Isa.Sat F σ nIn body) (hτ : Isa.Sat F τ nIn body) (h : ∀ (i : Nat), i ∈ pub → i < nIn → σ i = τ i)
  {a : Isa.Atom} (ha : Isa.Atom.isPub (Isa.Sym.pubNodes nIn pub body) a = Bool.true) :
  Isa.Atom.eval σ a = Isa.Atom.eval τ a
'Isa.Sym.pubNodes_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/Sym/ValueSound.lean:588
Isa.Sym.mkOp_sound {k : Isa.Sym.Aligns} {o : Isa.Op} {x y z : Isa.Sym.SV} {b : Isa.Sym.Bld} {F : Isa.Calls}
  {cx : Isa.Sym.Ctx} {u v w : Isa.W} (hk : k.Ok cx.β) (h : Isa.Sym.Bld.Holds F cx.σ (Isa.Sym.mkOp k o x y z b).snd)
  (hx : Isa.Sym.SV.Is cx x u) (hy : Isa.Sym.SV.Is cx y v) (hz : Isa.Sym.SV.Is cx z w) :
  Isa.Sym.SV.Is cx (Isa.Sym.mkOp k o x y z b).fst (o.eval u v w)
'Isa.Sym.mkOp_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/RealizableSound.lean:76
Isa.Witness.realizable_met {p : Isa.Core.Program} {c : Isa.Contract} (h : Isa.Witness.realizable p c = Bool.true) :
  ∃ env β, Isa.Core.Loaded env p ∧ Isa.Layout env p c β ∧ ∀ (x : List Isa.W), ∃ s, Isa.Contract.Pre env p c β x s
'Isa.Witness.realizable_met' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/RealizableSound.lean:141
Isa.Witness.twice_unmet (env : Isa.Core.Env) (p : Isa.Core.Program) (β : Nat → Isa.W) (s : Isa.Core.State) :
  ¬Isa.Contract.Pre env p Isa.Witness.twice β [0, 1] s
'Isa.Witness.twice_unmet' depends on axioms: [propext, Quot.sound]
-- lean/Isa/Example.lean:19
Isa.Example.accepted :
  Option.map (fun x => x.snd.body) (Isa.Sym.check Isa.Example.prog Isa.Example.job) =
    Option.some
      [Isa.Stmt.op Isa.Op.popcnt (Isa.Atom.n 0) (Isa.Atom.c 0) (Isa.Atom.c 0),
        Isa.Stmt.op Isa.Op.popcnt (Isa.Atom.n 1) (Isa.Atom.c 0) (Isa.Atom.c 0)]
'Isa.Example.accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/ObserverTest.lean:60
Isa.ObserverTest.all_rules (r : Isa.Core.LeakRule) : r ∈ Isa.Core.LeakRule.all
'Isa.ObserverTest.all_rules' depends on axioms: [propext]
-- lean/Isa/LinkTest.lean:23
Isa.Link.Test.accepted :
  (Isa.Link.Test.okX Isa.Link.Test.x86Bytes && Isa.Link.Test.okA Isa.Link.Test.armWords) = Bool.true
'Isa.Link.Test.accepted' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkTest.lean:25
Isa.Link.Test.linked (base : Isa.W) :
  Isa.Link.Linked Isa.Link.Test.x86 (Isa.Link.Test.x86Image Isa.Link.Test.x86Bytes) Isa.Core.Observer.standard base
'Isa.Link.Test.linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkTest.lean:31
Isa.Link.Test.refusedX :
  ([Isa.Link.Test.x86Bytes.set 2 246, Isa.Link.Test.x86Bytes.set 3 117, Isa.Link.Test.x86Bytes.set 4 10,
          Isa.Link.Test.x86Bytes.set 4 3, Isa.Link.Test.x86Bytes.set 5 204, Isa.Link.Test.x86Bytes.set 11 248,
          (Isa.Link.Test.x86Bytes.set 16 31).set 17 0].all
      fun x => !Isa.Link.Test.okX x) =
    Bool.true
'Isa.Link.Test.refusedX' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkTest.lean:35
Isa.Link.Test.refusedA :
  ([Isa.Link.Test.armWords.set 0 3489660929, Isa.Link.Test.armWords.set 1 2432712737,
          Isa.Link.Test.armWords.set 1 2432720930, Isa.Link.Test.armWords.set 2 2483027969,
          Isa.Link.Test.armWords.set 4 2432697344, Isa.Link.Test.armWords.set 4 3573752639].all
      fun x => !Isa.Link.Test.okA x) =
    Bool.true
'Isa.Link.Test.refusedA' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkTest.lean:39
Isa.Link.Test.places :
  (Isa.Link.fits (Isa.Link.Test.x86Image Isa.Link.Test.x86Bytes) 8 &&
        Isa.Link.fits (Isa.Link.Test.armImage Isa.Link.Test.armWords) 4096 &&
      [[(260, Isa.Link.Test.block)], [(0, Isa.Link.Test.block)],
            [(256, Isa.Link.Test.block), (256, Isa.Link.Test.block)]].all
        fun d =>
        !Isa.Link.fits
            (have __src := Isa.Link.Test.x86Image Isa.Link.Test.x86Bytes;
            { a64 := __src.a64, bytes := __src.bytes, labels := __src.labels, data := d })
            8) =
    Bool.true
'Isa.Link.Test.places' depends on axioms: [propext]
-- lean/Isa/LinkTest.lean:48
Isa.Link.Test.openX :
  Isa.Link.Passes Isa.Link.Test.x86 Isa.Link.Test.x86Object Isa.Core.Observer.standard 3 2 Isa.Link.Test.wx.val
'Isa.Link.Test.openX' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkTest.lean:49
Isa.Link.Test.openA :
  Isa.Link.Passes Isa.Link.Test.arm Isa.Link.Test.armObject Isa.Core.Observer.standard 4 1 Isa.Link.Test.wa.val
'Isa.Link.Test.openA' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkTest.lean:51
Isa.Link.Test.linkedX (c : Isa.Link.Choice) (base : Isa.W) :
  Isa.Link.Resolved Isa.Link.Test.x86 (Isa.Link.Test.x86Object.link c) Isa.Core.Observer.standard base →
    Isa.Link.Linked Isa.Link.Test.x86 (Isa.Link.Test.x86Object.link c) Isa.Core.Observer.standard base
'Isa.Link.Test.linkedX' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkTest.lean:54
Isa.Link.Test.resolved (base : Isa.W) :
  Isa.Link.Resolved Isa.Link.Test.x86 (Isa.Link.Test.x86Object.link (fun x => 512, fun x x_1 => 505))
    Isa.Core.Observer.standard base
'Isa.Link.Test.resolved' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkTest.lean:58
Isa.Link.Test.relaxed (base : Isa.W) :
  Isa.Link.Owed.Holds { a64 := Bool.true, bytes := [31, 32, 3, 213, 65, 0, 0, 16], labels := [] } base
    (Isa.Link.Owed.pair 0 1 12)
'Isa.Link.Test.relaxed' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkTest.lean:62
Isa.Link.Test.saved_plain (g : Isa.Sig) (h : g.lost = []) : g.saved = Isa.calleeSaved ++ g.kept
'Isa.Link.Test.saved_plain' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkTest.lean:63
Isa.Link.Test.saved_lost :
  { entry := 0, args := [], stack := 8, alias := Bool.false, kept := [8], lost := [3] }.saved =
    [5, 12, 13, 14, 15, Isa.Core.Loc.mxcsr, 8]
'Isa.Link.Test.saved_lost' does not depend on any axioms
-- lean/Isa/LinkSound.lean:497
Isa.Link.part_idle {I : Isa.Image} {o : Isa.Core.Observer} {p : Isa.Core.Program} {i m : Nat} {l : List Isa.Link.Owed}
  {k : Nat} {x : Isa.Core.Instr} (h : Isa.Link.part p I o i m = Option.some l) (h1 : i ≤ k) (h2 : k < i + m)
  (hx : p.code[k]? = Option.some x) (e : Isa.Core.sem (Isa.Core.Instr.seenBy o x) = Option.some { }) :
  ∃ y n, Isa.Link.decode I.a64 (List.drop (I.labels.getD k 0) I.bytes) = Option.some (y, n) ∧ y.mn = x.mn
'Isa.Link.part_idle' depends on axioms: [propext, Quot.sound]
-- lean/Isa/LinkSound.lean:564
Isa.Link.Linked.ofParts {I : Isa.Image} {base : Isa.W} {o : Isa.Core.Observer} {p : Isa.Core.Program} (m n : Nat)
  (len : p.code.length ≤ m * n) (hl : I.bytes.length ≤ 2 ^ 64) (hb : I.a64 = Bool.true → BitVec.toNat base % 4096 = 0)
  (h : ∀ (j : Nat), j < n → Isa.Link.partOk p I o (m * j) m = Bool.true) : Isa.Link.Linked p I o base
'Isa.Link.Linked.ofParts' depends on axioms: [propext, Classical.choice, Quot.sound]
-- lean/Isa/LinkSound.lean:727
Isa.Link.fits_ok {I : Isa.Image} {al : Nat} (h : Isa.Link.fits I al = Bool.true) :
  I.Possible fun x => BitVec.toNat x % al = 0
'Isa.Link.fits_ok' depends on axioms: [propext, Quot.sound]
(80, 188, 149, 322)
(15, 10)
```

## Appendix B · SailArm recorded signatures and logical dependencies

From the source note’s `results/sail-report-arm.txt:8–113` with declaration locations added. These are the author’s outputs. The local build limitation in section 5 applies.

```text
-- lean/sail/SailArm/Follows.lean:32
SailArm.follows : SailArm.Follows
-- lean/sail/SailArm/All.lean:63
SailArm.decode_refines {w : BitVec 32} {x : Isa.Core.Instr} (h : Isa.A64.decode w = some x) : SailArm.RefinesWord w x
-- lean/sail/SailArm/All.lean:57
SailArm.forms_refine (F : SailArm.Form) :
  F ∈ SailArm.forms → ∀ (w : BitVec 32) (i : Isa.A64.Ins), F.fits w i = true → SailArm.Refines w i (F.off w)
-- lean/sail/SailArm/AAdr.lean:73
SailArm.adrPair : SailArm.Adr
-- lean/sail/SailArm/Program.lean:301
SailArm.simulates {I : SailArm.Image} {fs : List (List SailArm.Form)} {p : Isa.Core.Program} (A : SailArm.Adr)
  (N : SailArm.Refines SailArm.nopW Isa.A64.Ins.nop none) (h : SailArm.check I p.code fs I.pos 0 I.words = true)
  (hp : (I.pos.all fun x => x≤bI.words.length) = true) : SailArm.Simulates p I
-- lean/sail/SailArm/Witness2.lean:189
SailArm.witness (s : Isa.Core.State)
  (h :
    ∀ (l : Isa.Core.Loc),
      l ∈ [Isa.A64.nLoc, Isa.A64.zLoc, Isa.A64.cLoc, Isa.A64.vLoc, Isa.A64.ditLoc] → BitVec.toNat (s.reg l) < 2) :
  ∃ σ, SailArm.Rel SailArm.twoBlocks s σ ∧ ∀ (f : SailArm.Need), SailArm.Need.holds SailArm.twoBlocks σ f
-- lean/sail/SailArm/Witness2.lean:175
SailArm.witness' (w a : Bool) (s : Isa.Core.State)
  (h :
    ∀ (l : Isa.Core.Loc),
      l ∈ [Isa.A64.nLoc, Isa.A64.zLoc, Isa.A64.cLoc, Isa.A64.vLoc, Isa.A64.ditLoc] → BitVec.toNat (s.reg l) < 2) :
  ∃ σ,
    SailArm.Rel SailArm.twoBlocks s σ ∧
      (∀ (f : SailArm.Need),
          SailArm.Need.holds SailArm.twoBlocks σ f ↔
            if f = SailArm.Need.noPac ∨ f = SailArm.Need.noBti then a = false else w = true) ∧
        SailArm.Boot w a σ
-- lean/sail/SailArm/Calls.lean:94
SailArm.aapcs_on {places : Isa.W → Prop} {o : Isa.Core.Observer} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} {I : Isa.Image}
  (h : I.Aapcs places o g spec) : SailArm.AapcsOn I places o g spec
-- lean/sail/SailArm/Calls.lean:99
SailArm.valid_on {places : Isa.W → Prop} {o : Isa.Core.Observer} {c : Isa.Contract} {f : List Isa.W → List Isa.W}
  {I : Isa.Image} {P : List Isa.W → Prop} (a64 : I.a64 = true) (n : c.exit ≠ Isa.Val.any) (h : I.Valid places o c f P) :
  SailArm.ValidOn I places o c f P
-- lean/sail/SailArm/Calls.lean:104
SailArm.on_sail {o : Isa.Core.Observer} {s : Isa.Core.State} {I : Isa.Image} {base : Isa.W} {K : Isa.W → Prop}
  {may : Compose.May} {Q : Isa.Core.State → Prop}
  (h :
    I.In base s.mem →
      ∀ (u : Nat → Isa.Core.Loc → Isa.W),
        ∃ n s' es,
          Isa.runM Isa.A64.fetch o n u s = some (s', es) ∧
            (Q s' ∧
                ∀ (e : Isa.Core.Event),
                  e ∈ es →
                    I.Runs base e ∧ K e.rip ∧ ∀ (j : Nat), j < e.size → may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧
              BitVec.toNat s'.rip < 2 ^ 55) :
  SailArm.OnSail I base o K s may Q
-- lean/sail/SailArm/Calls.lean:109
SailArm.hosted {I : Isa.Image} {base : Isa.W} (small : BitVec.toNat base + I.bytes.length ≤ 2 ^ 21) :
  SailArm.Hosted I base
-- lean/sail/SailArm/Ends.lean:95
SailArm.takes {base : Isa.W} {p : Isa.Core.Program} {I : SailArm.Image} {dat : Nat → Isa.W} {fs : List SailArm.Need}
  (S : SailArm.Simulates p I) (V : SailArm.Rows p I) (L : Compose.Inj p (I.sym base dat)) :
  Compose.Takes p (I.sym base dat)
    (fun i => ∀ (f : SailArm.Need), f ∈ SailArm.needs (I.words.getD (I.pos.getD i 0) 0) → f ∈ fs)
    (SailArm.Ends p I base dat fs)
-- lean/sail/SailArm/Ends.lean:121
SailArm.carries {p : Isa.Core.Program} {I : SailArm.Image} {q : Isa.Core.Program} {fs : List SailArm.Need} (k : Nat)
  (S : SailArm.Simulates p I) (W : SailArm.Rows p I) (small : I.words.length < 2 ^ 32)
  (s : Compose.subOk k.testBit q p = true) (f : SailArm.covered k.testBit fs I.pos 0 0 I.words = true) (base : Isa.W)
  (dat : Nat → Isa.W) :
  Isa.Core.Loaded (Compose.envOf q (I.sym base dat)) q ∧
    Compose.Carries1 (Compose.envOf q (I.sym base dat)) (SailArm.Ends p I base dat fs)
-- lean/sail/SailArm/Pac.lean:15
SailArm.step_bti {T : SailArm.Setup} {s : Isa.Core.State} {σ : SailArm.St} (R : SailArm.Rel₀ T s σ)
  (b : (SailArm.get σ Armv9.Register.PSTATE).BTYPE ≠ 3#2) (C : SailArm.CodeAt T s.rip (3573752927#32) σ) :
  ∃ τ,
    SailArm.sailStep σ = EStateM.Result.ok () τ ∧
      SailArm.Rel T { reg := s.reg, mem := s.mem, rip := s.rip + 4 } τ ∧
        SailArm.Frame T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ ∧
          SailArm.Same T σ τ ∧
            SailArm.Touched T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ ∧
              SailArm.get τ Armv9.Register.BTypeCompatible = true
-- lean/sail/SailArm/Pac.lean:24
SailArm.step_pac {T : SailArm.Setup} {s : Isa.Core.State} {σ : SailArm.St} {r' : Isa.W} (R : SailArm.Rel T s σ)
  (C : SailArm.CodeAt T s.rip (3573752639#32) σ)
  (S : SailArm.Signs T σ (s.reg (Isa.A64.xLoc 30)) (s.reg Isa.A64.spLoc) r') :
  ∃ τ,
    SailArm.sailStep σ = EStateM.Result.ok () τ ∧
      SailArm.Rel T { reg := SailArm.upd s.reg (Isa.A64.xLoc 30) r', mem := s.mem, rip := s.rip + 4 } τ ∧
        SailArm.Frame T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ ∧
          SailArm.Same T σ τ ∧
            SailArm.Touched T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ
-- lean/sail/SailArm/Pac.lean:37
SailArm.step_aut {T : SailArm.Setup} {s : Isa.Core.State} {σ : SailArm.St} {r : Isa.W} (R : SailArm.Rel T s σ)
  (C : SailArm.CodeAt T s.rip (3573752767#32) σ)
  (S : SailArm.Signs T σ r (s.reg Isa.A64.spLoc) (s.reg (Isa.A64.xLoc 30))) :
  ∃ τ,
    SailArm.sailStep σ = EStateM.Result.ok () τ ∧
      SailArm.Rel T { reg := SailArm.upd s.reg (Isa.A64.xLoc 30) r, mem := s.mem, rip := s.rip + 4 } τ ∧
        SailArm.Frame T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ ∧
          SailArm.Same T σ τ ∧
            SailArm.Touched T { rip := s.rip, addr := 0, size := 0, isStore := false, leaks := [] } σ τ
-- lean/sail/SailArm/SignsStock.lean:51
SailArm.stock_signs {p2 fp : Bool} {σ : SailArm.St} {T : SailArm.Setup} (b : SailArm.Stock p2 fp σ) (r : BitVec 48)
  (sp : Isa.W) :
  SailArm.Signs T σ (SailArm.sign' (0#64) r) sp
    (SailArm.sign'
      (SailArm.qarma (SailArm.sign' (0#64) r) sp (SailArm.get σ Armv9.Register.APIAKeyHi_EL1)
        (SailArm.get σ Armv9.Register.APIAKeyLo_EL1))
      r)
'SailArm.follows' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.decode_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.forms_refine' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.adrPair' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.simulates' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.witness'' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.aapcs_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.valid_on' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.on_sail' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.hosted' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.takes' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.carries' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.step_bti' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.step_pac' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.step_aut' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailArm.stock_signs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Appendix C · SailX86 recorded signatures and logical dependencies

From the source note’s `results/sail-report-x86.txt:29–80` with declaration locations added. These are the author’s outputs. The local build limitation in section 5 applies.

```text
-- lean/sail/SailX86/All.lean:134
SailX86.simulates : SailX86.Simulates
-- lean/sail/SailX86/All.lean:135
SailX86.walks : SailX86.Walks
-- lean/sail/SailX86/All.lean:46
SailX86.decode_refines {bs : Isa.X86.Dec.Bytes} {x : Isa.Core.Instr} {n : Nat}
  (h : Isa.X86.decode bs = some (SailX86.strip x, n)) : SailX86.Refines (List.take n bs) x
-- lean/sail/SailX86/Witness.lean:139
SailX86.witness (s : Isa.Core.State)
  (h :
    ∀ (l : Isa.Core.Loc),
      l ∈ [Isa.Core.Loc.cf, Isa.Core.Loc.zf, Isa.Core.Loc.sf, Isa.Core.Loc.of] → BitVec.toNat (s.reg l) < 2)
  (hm : BitVec.toNat (s.reg Isa.Core.Loc.mxcsr) < 2 ^ 16) :
  ∃ σ, SailX86.Rel SailX86.twoBlocks s σ ∧ ∀ (f : SailX86.Need), SailX86.Need.holds σ f
-- lean/sail/SailX86/Bare.lean:8
SailX86.witness' (s : Isa.Core.State)
  (h :
    ∀ (l : Isa.Core.Loc),
      l ∈ [Isa.Core.Loc.cf, Isa.Core.Loc.zf, Isa.Core.Loc.sf, Isa.Core.Loc.of] → BitVec.toNat (s.reg l) < 2)
  (hm : BitVec.toNat (s.reg Isa.Core.Loc.mxcsr) < 2 ^ 16) :
  ∃ σ, SailX86.Rel SailX86.twoBlocks s σ ∧ ∀ (f : SailX86.Need), ¬SailX86.Need.holds σ f
-- lean/sail/SailX86/Encodings.lean:7
SailX86.sample_read : SailX86.sample.all SailX86.reads = true ∧ 1500 ≤ SailX86.sample.length
-- lean/sail/SailX86/Encodings.lean:9
SailX86.rows_hit :
  SailX86.hits Isa.X86.Dec.hd Isa.X86.Dec.HRow.is Isa.X86.Dec.HRow.ins Isa.X86.legacyRows SailX86.sample.legacy = true ∧
    SailX86.hits Isa.X86.Dec.vhd Isa.X86.Dec.VRow.is Isa.X86.Dec.VRow.ins Isa.X86.vexRows SailX86.sample.vex = true ∧
      SailX86.hits Isa.X86.Dec.ehd Isa.X86.Dec.ERow.is Isa.X86.Dec.ERow.ins Isa.X86.evexRows SailX86.sample.evex = true
-- lean/sail/SailX86/Closing.lean:12
SailX86.sysV {o : Isa.Core.Observer} {I : Isa.Image} {al : Isa.W → Prop} {g : Isa.Sig}
  {spec : List (List Isa.Core.Byte) → Isa.W → List (List Isa.Core.Byte) → Prop} (ho : Isa.Core.LeakRule.accessMask ∈ o)
  (h : I.SysV al o g spec) : SailX86.SysVOn I al o g spec
-- lean/sail/SailX86/Closing.lean:13
SailX86.valid {o : Isa.Core.Observer} {I : Isa.Image} {al : Isa.W → Prop} {c : Isa.Contract}
  {f : List Isa.W → List Isa.W} {P : List Isa.W → Prop} (ho : Isa.Core.LeakRule.accessMask ∈ o) (x86 : I.a64 = false)
  (ex : c.exit ≠ Isa.Val.any) (h : I.Valid al o c f P) : SailX86.ValidOn I al o c f P
-- lean/sail/SailX86/Closing.lean:14
SailX86.ends {o : Isa.Core.Observer} {s : Isa.Core.State} {I : Isa.Image} {base : Isa.W}
  (ho : Isa.Core.LeakRule.accessMask ∈ o) {K : Isa.W → Prop} {may : Compose.May} {Q : Isa.Core.State → Prop}
  (G :
    I.In base s.mem →
      ∀ (u : Nat → Isa.Core.Loc → Isa.W),
        ∃ n s' es,
          Isa.runM Isa.X86.fetch o n u s = some (s', es) ∧
            Q s' ∧
              ∀ (e : Isa.Core.Event),
                e ∈ es →
                  (K e.rip ∧ ∀ (j : Nat), j < e.size → may e.isStore (e.addr + BitVec.ofNat 64 j)) ∧ I.Runs base e) :
  SailX86.Ends I base o K s may Q
-- lean/sail/SailX86/Closing.lean:18
SailX86.hosted {I : Isa.Image} {base : Isa.W} (small : BitVec.toNat base + I.bytes.length + 14 ≤ 2 ^ 21) :
  SailX86.Hosted I base
'SailX86.simulates' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.walks' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.decode_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.witness' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.witness'' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.sample_read' depends on axioms: [propext, Quot.sound]
'SailX86.rows_hit' depends on axioms: [propext, Quot.sound]
'SailX86.sysV' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.valid' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.ends' depends on axioms: [propext, Classical.choice, Quot.sound]
'SailX86.hosted' depends on axioms: [propext, Classical.choice, Quot.sound]
```

