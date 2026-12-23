# Lean 4 claim-vs-proven audit · 000003 Fast ML-KEM, ML-DSA and SHA-3

**Verdict — partial independent verification.** Lean 4.34.1 accepted all 57 proposition definitions and 11 original exported proofs in isolation. I also checked the general C/assembly composition theorem and both directions of the ML-KEM and ML-DSA contract transfers. The remaining 46 exports include all 27 per-target results. They have matching proof declarations but I cannot certify their full dependency chains from this run. The bundled full-check record fails the repository's own source verification. Two details of the documented model are narrower than the Lean definitions. Neither example refutes an exported theorem or demonstrates an implementation leak.

**Source root** `<repo>/notes/000003-fast-mlkem-mldsa`  
**Audit output** `<audit_root>/megaswarm_wave2_applied/000003-fast-mlkem-mldsa/results/`  
**Source references** use the nearest stated directory for abbreviated filenames. The [contract appendix](contracts.md) gives their full paths.

**Revision** `a9d52cd52f439085d5bcb306a8c318cd258878e9` on 2026-12-22. Paths beginning with `lean/`, `code/`, `bench/`, `writeup/`, `results/` or `../` refer to the source root. Artifact links are relative to this report. All builds used private copies in the audit output.

## 1. What I could verify

The note claims implementation correctness, buffer safety and a specified dependence of traces (README.md:15,139–145 and SOUNDNESS.md:3–5). It expressly disclaims a scheme-security theorem. A clean axiom list for a proposition definition says nothing by itself about the existence of a proof. I counted a proof below only when Lean accepted the original theorem body against the original `Challenge` type.

| Checked exports in namespace `Solution` | What the checking establishes | Source |
|---|---|---|
| `fips202` | Equality of the real permutation to KECCAK-p[1600,24], equality of the contract hash family to the imported transcription, prefix and block-state facts for every round function, four fixed-length SHA3 outputs and arbitrary byte lengths of both SHAKE outputs | lean/Challenge.lean:176–182, lean/Solution.lean:134–137, lean/Proof/Twin/Sponge.lean:88–100,145 and lean/Proof/Twin/Sha3.lean:18–32 |
| `api`, `init`, `prepared`, `hashing` | Conditional dispatch, rejection of unknown prepared-key tags, six initializers, consequences for prepared keys and a specific init/absorb/absorb/squeeze sequence. The sequence results take a target-service premise. | lean/Challenge.lean:95–100, lean/Solution.lean:104–107, lean/Proof/Api/Exposes.lean:242, Init.lean:102, All.lean:8–15, Hashing.lean:152 |
| `enter`, `leave`, `fences` | Entry and exit contracts including listed register clearing and literal fence/barrier placements. The fences theorem is syntactic. | lean/Challenge.lean:77–88, lean/Solution.lean:101–103, lean/TCB/Modes.lean:28–68, lean/Proof/Edge/Modes.lean:15–97 |
| `watched` | All instructions of the enumerated assembly files use the specified observer, lack a public exemption, and meet the form predicate. | lean/Challenge.lean:117, lean/Solution.lean:115, lean/TCB/Observer.lean:6–10, lean/TCB/Forms.lean:49–53 |
| `depth` | A fitting program's given terminating call has a probed run preserving the original trace as a sublist, with size-preserving externals and a fresh probe name. | lean/Challenge.lean:148–150, lean/Solution.lean:121, lean/Proof/Top/Depth.lean:313–315 |
| `cleared` | In the specified runs, the portable clearing function's freed object contains exactly the specified number of zero bytes. | lean/Challenge.lean:168–170, lean/Solution.lean:133, lean/Proof/Left/Cleared.lean:51–64 |

[Selected.lean](Selected.lean) and [Edges.lean](Edges.lean) reproduce these declarations with reduced imports. [selected.log](selected.log) and [edges.log](edges.log) report only subsets of `propext`, `Classical.choice`, `Quot.sound`. These tests used the actual definitions and proofs, with no replacement axioms. The local check of `fips202` establishes the correspondence of two mathematical specifications. The connection of a specific program to them requires its target theorem.

### Additional checked proof structure

* [Join.lean](Join.lean) and [join-axioms.log](join-axioms.log) check `PQ.Join.joined {B : PQ.Build} {api : String → PQ.Meaning → Prop} (fit : PQ.Join.Checked B api) (h : B.Real api) : B.Joined api`. The first premise demands separation, direct calls, reserved/unique labels, API names, caller space and framing (lean/Proof/Join/Main.lean:10–17,373–377). The second comes from `PQ.Build.Proved.real` (lean/Proof/Top/Actual.lean:14–21). Applying the lemma to a target needs both, as in lean/Proof/Join/Targets.lean:81–101 and lean/Solution.lean:74–97.
* `PQ.Twin.Kem.raised` and `lowered` restrict the represented keys to the required lengths (lean/Proof/Twin/KemSame.lean:172–195). `PQ.Twin.Dsa.holds`, `proved`, `holds_back`, `proved_back` transport claims in both directions (lean/Proof/Twin/DsaSame.lean:210–221). `Meaning.Equiv` ranges over length-correct strings and `Matches` requires coverage of each destination contract (lean/Proof/Twin/Transfer.lean:10–16,41–59).
* `PQ.Ev.det` and `PQ.Ev.of_interpreter` cover determinism and successful interpreter runs (lean/Proof/Top/BigAgree.lean:9–10,376–379). `PQ.steps_iff` connects inductive steps to existence of a run length (lean/TCB/Steps.lean:7–9,17–25). `Ev` is inductive (lean/TCB/Big.lean:83–118). `Fetches` existentially quantifies a step count (lean/TCB/Bytes.lean:15). These definitions support the claim about absence of a fixed execution cutoff. The algorithmic limits in ML-DSA are separate.

The stack checker gives a concrete test of the execution-bound claim. The generated certificate uses 10,000 as its checking budget (lean/Proof/Stack/Command.lean:35–38). `PQ.Stack.closed_ok` turns a successful check with budget f into `Ok` for **every** n, and `Accepted` also quantifies over all n (lean/Proof/Stack/Check.lean:174, Run.lean:47 and Contract.lean:8–9). The separate lemmas `routine_framed`, `edge_framed` and `copy_framed` use that result at Contract.lean:216,224,268. [StackRules.lean](StackRules.lean) returned 0 ([stack-rules.log](stack-rules.log)). Here the budget can cause a certificate to fail. It does not exclude longer runs from the theorem.

## 2. Concrete findings

### F1 · The stored full-check PASS does not validate this checkout

The source record at `results/check-full.txt:1–2,88–105,129–132` lists a build, audit, replay and two other kernels. Its declared digest is **008d5cdc91b9b075**. Recomputing with the exact path list in line 2 returned **035dcedf27e186c2**. The working tree for the note was clean. [digest.log](digest.log) and [records.log](records.log) capture the results.

```text
$ python3 -B ../../tools/check/record.py check check-full
... 20 other records reported "holds" ...
results/check-full.txt was made from other files (. !*/results/* ... )
COUNT 21 records
exit=1
```

There are independent count discrepancies. The recorded build has 2,703 modules and the lock run has 59 statements (lines 89 and 95). Applying lean/tools/build.sh:13–16 to the present tree yields **2,722**, matching SOUNDNESS.md:403. The present lean/claims.lock:1–60 contains **57 Challenge entries plus three auxiliary witnesses**. The three extra names are expected in this file. The lock checker counts its whole current map (../../tools/lean/check.py:196–209).

The distinction matters because `check.sh:65–70,78–79,93–104` does not name `check-full` in the default record list. The record checker treats mismatches for unnamed check records as informational (../../tools/check/record.py:197–212 and ../../tools/check/README.md:53). I reran the default record validation subcommand with the arguments from check.sh:21,70 and ../../tools/check/lib.sh:101–103. It printed the same mismatch and returned **exit 0** ([default-records.log](default-records.log)). The following Bash command reproduces that subcommand from the source root.

```sh
python3 -B ../../tools/check/record.py check guards-aarch64 differential-{x86_64,aarch64,lean} fuzz-faults mutants-lean faults-{api,kem,dsa,kem_routine,dsa_routine,sample,ball,port,read}
```

This validates the behavior of the record checker in isolation. It does not establish that the entire quick suite passes. I cannot infer which change caused the difference, what was checked elsewhere, or that any proof is false. Regenerate the full record on this revision and explicitly validate it before using it as evidence for all 57 claims.

### F2 · The signing view includes an empty-string sponge

SOUNDNESS.md:73–90 lists the matrix and expansion of each commitment hash for ordinary signing and says an out-of-range key makes no attempt. In lean/Spec/DsaApi.lean:114–120 the list still has **1,024 slots** for signing on supplied μ. Inactive slots hold `[]`. Lines 129 and 146–152 map every slot to a hash without filtering it. The empty slot therefore supplies `(136, 0x1f, [])`. Under lean/TCB/Means.lean:35–39,62–68 and lean/TCB/Serves.lean:60–63 this grants the trace function the sequence of sponge states for the empty input. The proof-side witness explicitly allows it (lean/Witness/Claims/DsaContracts.lean:321–340). The table omits it.

[ViewCheck.lean](ViewCheck.lean):5–20,22–41 proves this for a concrete contract input. The ML-DSA-44 key is 2,560 bytes of `ff`, μ is 64 zero bytes and the randomness is 32 zero bytes. The input sizes and `pre` hold, `InRange` fails, and the first post-matrix hash descriptor is the empty one. [view.log](view.log) reports `Audit.concrete` with only the standard three axioms. This refutes a literal reading that only actual attempts contribute descriptors. The separate long-context case uses an empty list directly (lean/Spec/DsaApi.lean:122–124). For fixed Keccak this is public constant information. No trace dependence on the extra descriptor has been demonstrated. Include the padding case in the table or prove that the trace factors through a filtered view.

### F3 · The SHA-3 residue comparison also fixes the CPU field

SOUNDNESS.md:88,159–170 lists counters for hashing and no further values for “all others.” The state spans in lean/Spec/Sha3Api.lean:21,39–50 omit bytes 200–203. The `remaining` entry in lean/Spec/Left.lean:26–32 requires equality on **[200,216)**, which includes the four CPU bytes in addition to part of the counters. This is a premise of `Leaves` via `Part.Same` (lean/TCB/Left.lean:88–103). Initialization stores CPU there (lean/Proof/Api/Init.lean:49–50,86–88). The public API separately describes CPU in lean/TCB/Public.lean:109–113.

[TagCheck.lean](TagCheck.lean):5–23 constructs two initialization images for CPU values 1 and 257. Both select avx2, with identical `Sig.inCells` for the same absorb arguments. The extra comparison fails at byte 201. [tag.log](tag.log) reports `Audit.Tag.tag` with `propext` and `Quot.sound`. This demonstrates a missing equality condition in the target-level residue summary. It does not compare execution results or imply a secret remains. State that hash calls also agree on the stored public CPU value.

## 3. Claim register and actual hypotheses

All 57 exports are closed declarations of the form `theorem name : Challenge.name`. Quantifiers, preconditions and implications occur inside the proposition and its definitions. Appendix A reproduces every exact signature and proposition. The [per-theorem table](export-status.tsv) records proof status separately from statement dependencies. “Source” means I read the statement and proof path without completing that export's build. “Checked” refers to section 1.

### Target-level implementation claims

* **27 target propositions, source.** Eight assembly targets (avx2, avx512y, avx512, zen, neon, sha3, v2, apple) and one portable target each expose 24 ML-KEM, 37 ML-DSA and two hash functions (SOUNDNESS.md:23–28, lean/Challenge.lean:45–71, lean/Solution.lean:74–100). The API lists are in lean/Spec/KemApi.lean:129–135, DsaApi.lean:277–286 and Sha3Api.lean:52–54. The keys or state interpretation are existential, per target. Example proof entry points are lean/Proof/Kem/Proved/avx2.lean:5–7, Dsa/Proved/avx2.lean:4–5 and Sha3/Proved/avx2.lean:5–7.
* **Valid calls and results.** `ServesWith` requires loaded program data, fitting arguments, plain buffer cells, initialized inputs and `μ.pre`. It demands an actual successful `Ev` derivation, the trace condition, a postcondition with matching output cells or zero status with `fails` and `Spared`, preserved memory shape and writes restricted to allowed spans (lean/TCB/Serves.lean:7–32). `Spared` concerns secret output buffers with no clobbered spans. Read safety comes through the evaluation rules and memory checks, not just the final memory equality (lean/TCB/Big.lean:22–46, lean/base/NistP/Edge/Core.lean:68–75,198–203,341–342). `Fits` checks alignment, writability and disjointness whenever either area is written. The external-routine version uses widened block bounds and treats uninitialized cells through `Fills` (lean/TCB/Means.lean:87–105,129–148).
* **ML-KEM-512/768/1024.** The contracts call the imported deterministic internal algorithms on bytes (lean/Spec/KemApi.lean:20–32,59–79,97–127 and ../000014-standards/lean/Standards/Fips203.lean:219–238,483–503). `Ends` universally requires successful sampling of all matrix entries for the chosen seed. It is present even for encoded-key operations that could reject a bad key. Invalid encapsulation/decapsulation keys may fail their respective checks. Ciphertext rejection inside decapsulation belongs to the standard result. Prepared use requires an encoded-key witness and constrains the postcondition for **every** represented key.
* **ML-DSA-44/65/87.** The functions use the imported standard's key generation, message and supplied-μ algorithms (lean/Spec/DsaApi.lean:27–31,138–174,203–275 and ../000014-standards/lean/Standards/Fips204.lean:837,875,909–921,954,999–1014). `FullA`, `FullS`, `FullC` use 1,008, 544 and 272 bytes. `GivesUp` permits 1,024 prior rejections or challenge exhaustion following rejections (lean/Spec/DsaApi.lean:47–50,91–101). These are permitted failure reasons. They do not require every execution to stop exactly at those limits. `Returns` requires `some true` for status 1 and permits status 0 on an otherwise valid verification at a sampler bound. Key generation may leave an unconstrained public key on failure while zeroing the encoded private key. Signing checks short-vector range, not the entire key-generation relation. Contexts are limited to 255 bytes. The μ helper checks a 32-bit domain parameter with accepted values 0 and 1. The caller supplies tr and is responsible for any OID and prehash, or for a separately supplied μ (SOUNDNESS.md:54–58).
* **Hash objects.** `Proper` requires a fresh representation for the six named rates/suffixes and a single counter function of kind, input length and amount output. Absorb requires an unsqueezed state, squeeze continues from the previous offset, with `n < 2^64`. The model uses a 220-byte 8-aligned object in the target and a 256-byte 64-aligned buffer at initialization (lean/Spec/Sha3Api.lean:10–54, lean/Spec/Sequences.lean:14–31). The checked `hashing` assumes `cpu < 2^32`, `Proper` and `Offers`, non-null pointer arguments, lengths below 2^64, and the same program and CPU throughout. `prepared` also requires `Offers` and covers copies with the specified alignment, including rejected preparations (lean/TCB/Public.lean:190–214, lean/Spec/Sequences.lean:35–54, SOUNDNESS.md:119–128).

### How the leakage and assembly claims fit together

* `Build.Holds` is the conjunction of `Build.Proved` and `Build.Joined` at real Keccak (lean/TCB/Joined.lean:126–132). `Proved` chooses auxiliary predicates and contracts, requires actual backing at real Keccak, backing for the stand-ins, consistency for every `π`, and `Blind` for the linked stand-in program (lean/TCB/Claim.lean:88–107, Standins.lean:46–65). `Acts` has a found label, loaded environment, layout, addresses below the last 4 GiB, contract and meaning preconditions, a fixed trace map and a returning run satisfying the postcondition and event safety (Claim.lean:18–26).
* `Joined` requires framing and a results relation and classes with `Runs`, `Compares`, `Derived` and `Recording`. Each external implementation choosing allowed results must give `Calm`. The calling relation checks registers, stack, data, object positions, separation and x86 MXCSR. The return relation constrains preserved state, return address, output and accesses (lean/TCB/Joined.lean:52–73,84–129). The **existence** guarantee for a frame needs at most 2^20 objects, sizes at most 2^32, alignments dividing 2^32, no fixed object addresses and at most six or eight arguments. This more precise form qualifies SOUNDNESS.md:101. Calls at specified addresses are covered when they meet `Calls`.
* `Blind` chooses one trace map **before** round functions and external implementations. It receives the function name, signature, memory size, arguments, `seen` and `view` (lean/TCB/Serves.lean:54–63). `Perm.round` returns exactly 25 lanes of 64 bits for each input and constant, without bijectivity or probabilistic assumptions (lean/Spec/Keccak.lean:10–11,19–31,42–47). `View` can be the round function itself when hashes are unrestricted, or a list of entire sequences of states indexed by naturals (lean/TCB/Means.lean:35–68). The allowed routine terms have at most 512 nodes, at most two constant arguments below 1,024 and specialized postconditions (lean/TCB/Hashing.lean:6–41). This is a relational dependency claim. There is no running-time bound on the trace map.
* The portable target links six C files with signed wrap semantics for the five routine files. For real Keccak `Linked` assumes compliant `memcmp`. For arbitrary rounds two Keccak routines become external and `Blind` applies to the reduced program. The relation between these traces and the linked trace is explicitly unproved (lean/Gen/Text/Units.lean:6–15, lean/TCB/Link.lean:6–13, lean/TCB/Portable.lean:8–22, SOUNDNESS.md:115–117).
* Public dispatch uses `Exposes` for all 32-bit CPU values. The positive result assumes service by the selected target. `Answers` specifies the abstract boundary to target, entry and exit calls. Zero-length strings may be null. The wrapper trace can use status. A tag uses bit 31 and a target byte, and a failed public preparation writes zeros. Unknown tags have a separate refusal statement (lean/TCB/Public.lean:32–44,60–79,103–117,145–178). This leaves CPU detection outside the proof.

| Permitted information beyond placement, arguments and object count | Functions and lines |
|---|---|
| ρ for generation, ek for encapsulation/ek preparation, public portion of dk plus ciphertext where applicable, matrix streams and H(ek) where specified. Prepared encapsulation adds nothing, prepared decapsulation exposes ciphertext. | lean/Spec/KemApi.lean:47–79,97–127 |
| ρ and rejection verdicts for all 544 bytes per short-vector stream at generation. Opening a secret key exposes ρ and per-polynomial range flags. Signing additionally shows commitment hashes, first refused polynomial index when sampled, accepted signature and public hash streams. Prepared signing omits opening, with an existentially represented key chosen by classical choice for the view. See F2. | lean/Spec/DsaApi.lean:78–84,105–129,146–160,203–210,228–249 |
| All inputs and unrestricted hashes for verification and public-key preparation. μ computation shows public domain and lengths. SHA-3 shows counters. | lean/Spec/DsaApi.lean:162–174,211–217,251–275 and lean/Spec/Sha3Api.lean:39–50 |

### Other exports

* **Names and parsing, source.** `linking` checks reserved names, separation and uniqueness. `reading` requires exact parse equality for 17 preprocessed strings and their switch sets. `modes` prohibits references to entry/exit names inside targets. `calls` limits external callees. See lean/Challenge.lean:101–113,121–130,151–152 and lean/TCB/Stack.lean:65–71. I matched all 17 C text and 22 assembly SHA-256 annotations to the files in [inputs.tsv](inputs.tsv). This checks input identity, a different step from evaluating the parser or rerunning preprocessing.
* **Bytes, source.** `executes` covers the 22 enumerated objects, placement feasibility, text-to-byte execution preserving final state, restricted trace additions and barriers. It assumes resolved locations, image memory and no stores to code. `fetched` needs membership and `B.Runs E κ`, then separation of writable areas from code. `edges` starts with a text `Leaf` and possible image. `moves` excludes memory-source conditional moves at non-trap x86 positions. See lean/Challenge.lean:134–137, lean/Gen/Asm/Objects.lean:26–48, lean/TCB/Bytes.lean:15–57 and Moves.lean:8–13. The counts of 285,936 code bytes and 52,475 instructions are reported in SOUNDNESS.md:178, not independently reassembled here.
* **Stack, mixed.** `frames` bounds modeled needs using 16 bytes per call, 8 per variable, object sizes and alignment, 528 for routines, 128 for portable `memcmp`, and 33/144 KiB assembly-target limits. `depth` was checked separately. `stack_x86` and `stack_a64` presuppose the indicated contracts, layouts, a spare 4 KiB page and the address ceiling. They concern the modeled interruption relation, the 512-byte range and the x86 red zone (lean/Challenge.lean:141–156, lean/TCB/Frames.lean:9–34, Stack.lean:11–59 and SOUNDNESS.md:149–155).
* **Residue, mixed.** Each `left_T` compares two runs for the same round function and external behavior, equal arguments, memory size, allowed views and specified open parts, with nonempty buffers at object start. It compares freed arrays larger than eight bytes. Open values include the output public key, tr, message and context where specified, full prepared verification key and F3. `HoldsTr` identifies prepared-key bytes 64–127. `Clears` requires existence of compatible local externals and quantifies over such externals (lean/TCB/Left.lean:65–73,88–114, lean/Spec/Left.lean:9–41). The separate checked `cleared` covers one allocated object. Neither gives whole compiled-stack erasure (SOUNDNESS.md:157–174,290).



## 4. Arithmetic, algorithms and measurements

The mathematical identities below concern the library's implementation. The performance comparisons are observations from specified workloads. No export states optimality, instruction counts, a distribution of running times or a speedup.

| README.md | Claim and evidence level |
|---|---|
| 5–13,19–31 | The authors attribute 73–84% of ML-KEM-768 generation and 64–78% of ML-DSA-65 verification to Keccak on the measured cores. Offline beam search places serial hashes and independent samples in shared calls. The 768 AVX-512 illustration gives 43/13, 44/11 and 53/9 permutations/calls for generation, encapsulation and decapsulation. Three free lanes across nine calls hold the 27 matrix permutations. The DSA-65 pipeline fits 24 of 25 next-mask blocks in the commitment and expansion calls. Arm interleaves scalar Keccak with arithmetic. Prepared keys include the expanded matrix, hash and vectors, occupying 6,976, 49,984 and 40,832 bytes for the three examples. These are schedules and sizes for particular cases. The illustrations give no universal bound on sampler work. |
| 35–41 | AVX-512 uses one lane per register across four or eight states, with 90 instructions for the usual round and 99 with fewer ternary instructions on Zen. Single-state registers hold five lines over 𝔽₅. Substituting x = r + ay in (y, 2x + 3y) gives slope (2a + 3)⁻¹ when the denominator is nonzero. Thus 2 → 3 → 4 → 1, followed by a zero denominator. This checks the three-round regrouping argument. The authors report 31 instructions on average under their exclusions, 565 cycles per block on Granite Rapids, hardware-dependent exceptions, 101 logical instructions for scalar Arm with deferred rotations, and a mixed three-state round at 32.5 cycles. I did not repeat instruction timings. |
| 45–55 | ML-KEM uses signed 16-bit coefficients, a cached base product, 32-bit row sums and a final signed Montgomery reduction. Twisting each even or odd half by 17ʲ converts evaluation at 17^(2r+1) to a cyclic transform at powers of 17². The unnormalized seven-layer inverse leaves 128·17ʲ to remove. The claimed bound 30,559 fits signed 16 bits on x86. The note identifies one intermediate reduction for Neon ML-KEM-1024. For 2ᵈx = y + nq, rounding the quotient shifts by n, and n ≡ −y q⁻¹ mod 2ᵈ since q is odd. This gives the stated folded compression. The message contributes 2^(d−1) modulo q and the noise uses an in-register table. The register bounds for all generated routines were not independently regenerated. |
| 59–65 | A challenge product is a sum of 39, 49 or 60 signed negacyclic shifts. Windows at 256−i and 512−i of (−s,s,−s) implement the two signs. Offset coefficients j and j+128 occupy two nibbles. Subtracting 16 times the upper sum recovers the low sum modulo 256. With η = 2 the larger count gives 60·4 = 240. With η = 4, 49·8 exceeds a byte and the implementation splits the sum. Early refusal saves products. The 32-bit forward NTT uses Shoup products and 64-bit row accumulation. For b = (r + γ₂) mod q the claimed high part is ⌊max(b−1,0)/(2γ₂)⌋, implemented with a downward-rounded reciprocal. See tests below and section 5 for the separate secrecy argument. |
| 69–93 | The generator uses dependency scheduling, Arm software pipelines and timing-based annealing of register assignments and orders. The correctness claims refer to emitted programs, so optimal search is unnecessary. The ablations report changes from −1% to 85% depending on core and technique. The cyclic inverse, compression and windows have no separate ablation. Precomputation gains vary by operation and core. |
| 97–135,163 | Nine targets, standard encodings, C interface and Rust wrapper. Warm figures compare each operation with the fastest of 25 other libraries on ten server cores. Encoded-key comparisons depend on which competitors accept encoded keys. Cold caches, pauses, a busy sibling and vector width change the comparisons. The authors report eight losses in 600 cold/paused cells. The reusable components listed on line 163 include models, contracts, planners, search and benchmark tooling. |
| 139–159 | The source, assembly-byte, leakage and trusted-component claims are separated in sections 1–3 and 5. The authors report no detected dependence on 13 of 14 cores at assembly thresholds up to 2, 7, 20 and 50 cycles for hashes, KEM, DSA keys and a signing attempt respectively. They report a Zen 5 difference up to four constant-clock cycles, absent in core cycles. Their compiled-code taint results cover selected targets. Their caveats include Apple and Intel prefetchers, Ice Lake reload timing, transient loads on Zen, processor-mode availability and software mitigations with exemptions. These are the note's empirical reports. This audit did not validate processor behavior. |

### Independent arithmetic checks

Lean accepted the following dependency queries in [Arithmetic.lean](Arithmetic.lean) and [arithmetic.log](arithmetic.log). The first statement is exact as pretty-printed by Lean.

```text
PQ.Kem.pack_right (p : ℕ × ℕ) :
  p ∈ [(0, 1), (1, 1), (4, 4), (5, 5), (10, 10), (11, 11)] →
    ∀ x < 3329,
      PQ.Lanes.Small.eval (PQ.Kem.packer p.1 p.2 0) [2 ^ p.1 * ↑x % 3329] =
        ↑(PQ.Spec.Kem.compress p.2 (Fin.ofNat PQ.Spec.Kem.q x))
'PQ.Kem.pack_right' depends on axioms: [propext, Quot.sound]
```

This establishes the indicated packer equality over all residues in the listed configurations (lean/Proof/Kem/Packer.lean:5–15). I also checked dependencies of `PQ.Kem.fwd_st`, `bwd_st`, `dot_st` and `Job.gives` (lean/Proof/Kem/Lines.lean:37,47,129 and Gives.lean:213), and `PQ.Kem.Run.avx2.bytes2_means` and `bytes3_means` (lean/Proof/Kem/Run/avx2/bytes2Means.lean:4–5 and bytes3Means.lean:4–5). These last two concern actual AVX2 routines. Their dependencies contain only the three standard axioms. This evidence covers a subset of the path to `Solution.kem_avx2`.

From the copied note, I ran the following commands. I fixed the Python seed for repeatability.

```sh
(cd code && python3 -B -c 'import runpy,random;random.seed(3);runpy.run_path("tools/formulas.py")')
python3 -B lean/tools/bounds.py > "$out/bounds.log"
diff -u lean/tools/bounds.txt "$out/bounds.log"
python3 -B bench/results/figures.py
```

* [formulas.log](formulas.log) shows exit 0. The compression checks enumerate residues and bounded representatives (code/tools/formulas.py:27–39). Cyclic inversion and the merged factor use sampled vectors (lines 9–24,44–52). Decomposition uses boundaries and 100,000 sampled values per case (61–73). Challenge arithmetic tests chosen vectors and additional sums (75–96). The expected product counts 4.8/8, 6.6/11 and 9.5/15 are calculated from the model at lines 97–101.
* [bounds.log](bounds.log) matched the stored output byte for byte, [bounds.diff](bounds.diff) was empty. At uniform XOF output the largest displayed log₂ probabilities for DSA generation and verification are −351.7 and −364.6. The KEM entry figure beyond five blocks is −261.2. The latter gives no deterministic termination proof. The inputs and binomial calculation are at lean/tools/bounds.py:2–23.
* [figures.log](figures.log) recomputed the medians from recorded data. For ML-KEM and ML-DSA respectively these were **1.56× and 1.51×** warm with encoded keys, **2.44× and 2.26×** warm with prepared keys, 1.46× and 1.37× encoded from memory, and 1.43× and 1.44× encoded after a pause. No new hardware measurements were made.


## 5. Assumptions and disclosure

**The main boundaries are explicitly disclosed.** The proof obligations refer to formal programs, fixed byte encodings, functional inputs including the caller's randomness, and a particular observer. No `Challenge` proposition samples keys or defines a security game. The reader must distinguish a premise in Lean from an assumption that relates the model to the running library.

### Operational assumptions

| SOUNDNESS.md | What is assumed and how it matters |
|---|---|
| A1, line 232 and README.md:145 | Valid calls, correct lengths, initialized inputs, appropriate alignment, separation, writable memory, caller-provided randomness, integrity of stored keys and no concurrent buffer mutation. The assumptions exclude many erroneous C calls. |
| A2, line 233 | ML-KEM matrix sampling terminates. This is an explicit `Ends` premise in the contract. No totality theorem discharges it for all seeds. |
| A3, line 234 | The target instructions and claimed features work on the actual processor. Quantifying over all CPU words in the dispatch model does not verify detection in `cpu.c`. |
| A4, lines 235,238 | Timing of instructions outside the variable-time class is independent of operands. The note qualifies vendor coverage with DOITM and DIT, instructions outside vendor lists, lack of DIT on N1 and a measurement-based rule for Arm `cmeq`. |
| A5, lines 236,240 | The residue property needs local externals. Results and written values and positions depend on arguments and specified inputs, excluding padding. Uninitialized reads must depend only on arguments in the stated sense. The authors flag the latter as untested and dependent on the prior memory contents. |

### What must be trusted for an implementation claim

* **T1–T3** (SOUNDNESS.md:246–248,256). Trust the contract and claim definitions, correspondence of note 000014 to the standards, note 000015's machine semantics, observer, decoder and linking, and the C model. The separate Sail simulations impose code immutability, address ceilings of 2⁴⁷ on x86-64 and 2⁵⁵ on AArch64 and specific choices of unspecified values. Some flags and SVE bits are unrelated. There is no composed theorem proving that all premises hold together. Determinism and interpreter agreement each concern the chosen model.
* **T4–T5** (249–250,260–268). Trust token preparation, parsing, layout and ABI. Preprocessing uses empty system headers, strips pragmas, static assertions and `restrict`, evaluates offsets, changes some typing and copies wipe code. The `reading` proposition concerns the resulting text. The assembly parser executes when reading files. Compiled callers must satisfy `Calls` and `Answers` with trace-dependent placements. The missing-object case described in lean/Witness/Join/Absent.lean needs two possible placements for removed objects.
* **T6** (251,272–276,286–292). Trust the compiler to preserve results and leakage, the x86 rewrite by `loads.awk`, toolchain, binding, veneers, `memcpy`, `memmove`, `memset`, `memcmp` and substitutions. Assumptions include the specified flags such as `-fwrapv`, `-ffixed-x18` where applicable and `-fno-lto`, with eager binding on ELF. The C configuration is LP64 little-endian. Assembly byte coverage is specific to default ELF and GNU as/ld 2.42. The note excludes other layouts, section removal and macro variants. C-generated machine code, Rust and CPU detection are outside the proofs.
* **T7** (252). Trust Lean's kernel and the input statements. The authors report checks with con-leche and nanoda. F1 limits the use of the supplied full-run record for this revision. No secondary kernel was run here.

The note further discloses the 16-bit MXCSR model, including the bit-17 exception, the restore behavior with six exception flags set, and the omitted upper halves of v8–v15 (SOUNDNESS.md:140–147). Mode preservation involves an argument about C calls and the trusted library. The stack claims exclude `api.c` frames and most libc frames. Clearing omits small locals, assembly scratch and compiler retention of wipe stores. Address ceilings, tags, absent effective-type modeling, speculation, power and prefetching further restrict real-world interpretation (286–292).

### Probability and security arguments outside the proof

SOUNDNESS.md:60–69 explicitly calls the bounds computations. The uniform-XOF assumption is per input. The approximate 2⁻³²⁰ signing figure for generated keys additionally assumes independent attempts and uniform w and t₀. Arbitrary contract keys lack those guarantees. The largest signing number in the rerun of `bounds.py` is log₂ −321.1 under a simplified rejection model counting only z and r₀. I did not rerun the separate estimate in code/tools/signing.py.

README.md:63, SOUNDNESS.md:103–113,172 and writeup/signing-time.md:58–74 distinguish permitted leakage from a secrecy theorem. For generated keys the paper argument uses the public relation t = As₁ + s₂, the order of the checks and a random oracle. A correctly sized key passing range checks need not satisfy the generation relation. The argument protects the key and leaves message privacy outside its scope. It needs a step relating the full sequences of sponge states to the states a run uses. The formal trace function has no efficiency guarantee. The model here quantifies over deterministic round functions on fixed-width states. It gives no distribution on the functions.

The cited unforgeability result in note 000007 is described for that note's own bounded transcription, fresh generated keys and classical or quantum oracle queries, under MLWE and SelfTargetMSIS with MSIS for strong unforgeability. The paper identifies exclusions for HashML-DSA and verification on μ, two exceptions to the leakage correspondence (the final 32 of 544 short-stream bytes and 257–272 challenge bytes for ML-DSA-44/65), and a remaining classical-only step. No theorem links that game to this library. I did not independently audit the other note. The disclosure is material and explicit.


## 6. Proof integrity, vacuity and simplification

### Coverage of the source scan

[scan.py](scan.py) traversed all **2,767** Lean files under the source root, 119,645 lines. This was a whole-tree lexical and import inspection plus manual review of claims, contracts, key proof paths and flagged constructs. It was not a manual line-by-line proof review of every generated module. The [inventory](inventory.tsv) provides per-file digests, counts and import flags. [heads.tsv](heads.tsv) lists lexical declaration heads and [flags.tsv](flags.tsv) gives each raw hit with its path, line number and source line, including comments. See [scan.log](scan.log), [Challenge.imports](Challenge.imports) and [Solution.imports](Solution.imports). The graph recognizes 108 local files reachable from Challenge and 2,653 from Solution. It stops at external modules. Generated declarations are outside the reach of a lexical scan.

| Construct | Result and interpretation |
|---|---|
| `sorry`, `sorryAx`, `mkSorry`, `axiom`, `axioms`, `native_decide`, `bv_decide`, `ofReduceBool`, `trustCompiler`, `#print axioms` | Zero literal hits. The one `admit` match is prose at lean/Witness/Isolated/Fits.lean:2. I added separate axiom queries in the output directory. |
| `partial` | 87 hits include 85 literal definitions, one quoted definition in lean/Proof/Lanes/Quote.lean:37 and a comment in lean/Proof/Sample/EvalSound.lean:3. Uses include search, proof construction, parsing and tests. The separate `partial_fixpoint` occurrences in lean/Proof/Twin/Fips204.lean:187,206,218,354 and imported ../000014-standards/lean/Standards/Fips203.lean:235 and Fips204.lean:483,525,561,917 concern least fixed points. This explains why sampling may require a termination premise. |
| `opaque` | 29 hits. The 22 lean/Proof/Bytes/*/Worst.lean:7 cases and lean/Witness/Claims/Bytes.lean:35 choose a value of a worst-case witness type. See ../000015-processor-model/lean/Isa/LinkHoles.lean:42–44 and `Isa.Link.Worst.all` in selected.log. Existence via choice does not assert that the check succeeds. Two more hits concern elaboration, three are external functions at lean/tests/Seam.lean:20–22 and one is a comment at lean/Proof/Sample/Find.lean:386. |
| `unsafe`, `implemented_by`, `addDecl` | 102, 3 and 6 raw occurrences respectively. Compiled metaprogramming includes lean/Proof/Dsa/Long.lean:67–78. The replacements are at lean/base/NistP/Edge/QuietPlan.lean:23–25, Texts.lean:50–52 and lean/Proof/Lanes/Find.lean:305. Examples of declaration generation are lean/base/NistP/Read/Stage.lean:68,335–338 and lean/Proof/Bytes/Kernel.lean:23. These justify checking emitted declarations and replaying the proof terms. Their presence alone establishes no new logical axiom. |
| Classical definitions and exceptions | 110 `Classical` and 104 `noncomputable` raw hits. lean/basis.txt:3–5,20,60–62,75–76 records the opaque constants, interpreter exclusions, `Standards.Fips204.Accepted` classification and classical leakage choices. This is audit metadata. The imports and proof dependency queries remain necessary. |

### Is a premise empty?

There are meaningful safeguards against vacuity. `Callable` in lean/TCB/Claim.lean:70–72 quantifies over a successful lookup, so on its own it could hold for a missing label. `Build.Has` at lines 88–89 pairs it with `Acts` at lines 18–26, which demands a found label. `Callable` then needs a layout and pre-states for every correctly sized vector. `Consistent` at lines 76–78 requires actual external implementations as well as uniqueness on fitting calls. `ServesWith` demands an execution once its antecedents hold. `Executes` requires a possible placement (lean/TCB/Bytes.lean:28–31). The explicit `Offers`, `Pre`, `Ends`, `Local`, `Spare` and `Acts` restrictions still matter. No proof of universal satisfiability of all these assumptions together was obtained. I found no verified case of an entire export holding by an impossible hypothesis.

The note supplies witnesses and negative controls (SOUNDNESS.md:296–325, lean/Witness/Claims/Joined.lean:40–51,65–84, Sequences.lean:15–25,75–101, Lifted.lean:25–51 and Places.lean:14–35,44–70). [view.log](view.log) includes queries for `PQ.Witness.Places.shown`, `reasons` and `sets`. The authors report 150 KEM, 166 SHA-3 and 366 DSA local vector cases and 122/125, 205/205, 186/186 and 1,076/1,076 catches in the four statement-mutation groups (SOUNDNESS.md:345–358). They disclose three missed bound changes, six surviving generated edits, wipes with no detectable consequence and controls that mirror a definition (369–385). I did not rerun these suites. Controls support specific examples and cannot establish semantic completeness.

### Simplification and executable checks

[Fences.lean](Fences.lean) proves `Challenge.fences` directly by unfolding and using `decide +kernel`, with only `propext` in [fences.log](fences.log). The original lean/Proof/Edge/Modes.lean:92–97 already uses this approach. The [combined trial](Short.lean) also tried direct reduction for `Challenge.modes` and terminated with [exit 143](short.log). It produced no proof of that shortcut. The original lean/Proof/Api/Modes.lean:7–27 factors the check through name tables. No dramatic simplification was verified. F2 and F3 are reproducible Lean checks of differences in the **description** of the contracts. Neither proves the negation of a `Solution` type.


## 7. Commands, outcomes and reproducibility

All write-producing steps used the output directory. The build root below contains a private copy of the note's Lean and code inputs alongside the Lean sources of notes 000014 and 000015. The original checkout was read directly for inventory, source references and the record check.

```sh
out=<audit_root>/megaswarm_wave2_applied/000003-fast-mlkem-mldsa/results
src=<repo>/notes/000003-fast-mlkem-mldsa
python3 -B "$out/scan.py" "$src"
(cd "$src" && python3 -B ../../tools/check/record.py check check-full)
cd "$out/work/notes/000003-fast-mlkem-mldsa/lean"
```

Recorded build excerpts, in chronological order, from [build.log](build.log), [offline.log](offline.log) and [pinned.log](pinned.log).

```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ lake build Solution
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
exit=1

$ lake build Proof.Twin.Sha3 Challenge
✔ [557/557] Built Challenge (1.3s)
Build completed successfully (557 jobs).
exit=0

$ lake build Solution time limit 210 s
✔ [1692/1700] Built Proof.Kem.Run.avx2.unpack11 (9.3s)
audit time limit reached, stopping this build
exit -15
```

1. [offline.py](offline.py) temporarily removed the unavailable Git dependencies from the **copy** for the second command. The proposition graph has no Mathlib boundary imports. This reduced build supplied the initial objects.
2. I found a local cache, copied dependencies and checked all nine Git revisions against the pins, including Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612` ([pins.log](pins.log)). I restored the copied project's original Lake files. This was local cache reuse, without independent verification of all third-party binaries.
3. The pinned attempt used `LEAN_NUM_THREADS=2 python3 -B "$out/trybuild.py" 210 Solution`. The audit imposed the 210-second limit. The last progress counter is a dynamic Lake job count and cannot be interpreted as a completion fraction for the project. No Lean rejection was observed before termination. The note budgets 105 CPU hours for the build, 90 for replay and 330 for other kernels, with peak modules up to 24 GB (SOUNDNESS.md:399–403). This run did not complete `lake build Solution`, `check.sh full`, the repository's full proof audit, replay or alternative kernels. [PrintAll.lean](PrintAll.lean) contains the unexecuted full set of proof queries.
4. `lake env lean "$out/CheckAll.lean"` returned 0 under the restored configuration. [statement-pinned.log](statement-pinned.log) lists all 57 statements. Of their **definitions**, 46 depend on the three standard axioms, six on `propext` and `Quot.sound`, and five on `propext` alone. `lake env lean "$out/Arithmetic.lean"` also returned 0.
5. For the isolated exports I used [direct.sh](direct.sh), [subset.py](subset.py) and [withmath.py](withmath.py) to compile selected imports into a separate directory with Lean, reusing available Lake objects. See [direct.log](direct.log), [subset.log](subset.log), [withmath.log](withmath.log) and [join.log](join.log). These runs exercise the original proof bodies with smaller import sets. The verifier checks that each tested export occurs verbatim in the source. The independent stack compilation used `python3 -B "$out/withmath.py" Proof.Stack.X86 Proof.Stack.A64` after sourcing paths.sh ([stack-build.log](stack-build.log)).

To repeat the successful proof queries against the retained objects, run from the copy's Lean directory with `out` set as above.

```sh
source "$out/paths.sh"
lean -DautoImplicit=false "$out/Selected.lean"
lean -DautoImplicit=false "$out/Edges.lean"
for test in Join ViewCheck TagCheck Fences StackRules; do lean "$out/$test.lean"; done
```

Selected exact output follows. The linked logs provide all queried names.

```text
'Solution.api' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.watched' depends on axioms: [propext, Quot.sound]
'Solution.fips202' depends on axioms: [propext, Classical.choice, Quot.sound]
'Solution.fences' depends on axioms: [propext]
'PQ.Join.joined' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.concrete' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.Tag.tag' depends on axioms: [propext, Quot.sound]
```

[verify.py](verify.py) and [verification.log](verification.log) document final artifact checks. [export-status.tsv](export-status.tsv) maps each theorem to its statement, locations, local status and observed proof axioms. The copied work and direct build directories remain available for replay.

## Appendix A · Exact signatures and statements

These pairs reproduce the theorem headers from `namespace Solution` (lean/Solution.lean:71–72) and the proposition definitions from `namespace Challenge` (lean/Challenge.lean:40–41). Both open `PQ`. The latter file opens `Edge Code` at line 76, `Api` at 94 and `Spec Standards Standards.Fips202` at 175 in their respective sections. The additional definition at line 95 is `def archs : List Arch := [x86 Text.apiX86, a64 Text.apiA64]`. The snippets juxtapose the two namespaces for inspection. The proof bodies are in the cited source file. [Expanded contract sources](contracts.md) provide all 27 Spec and TCB files with original line numbers so nested hypotheses can be traced without unfolding abbreviations by hand.

#### `Solution.kem_avx2`

`lean/Solution.lean:74` and `lean/Challenge.lean:45–45`

```lean
theorem kem_avx2 : Challenge.kem_avx2
def kem_avx2 : Prop := ∃ K, Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => MlKem.api K "avx2"
```

#### `Solution.kem_avx512y`

`lean/Solution.lean:75` and `lean/Challenge.lean:46–46`

```lean
theorem kem_avx512y : Challenge.kem_avx512y
def kem_avx512y : Prop := ∃ K, Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => MlKem.api K "avx512y"
```

#### `Solution.kem_avx512`

`lean/Solution.lean:76` and `lean/Challenge.lean:47–47`

```lean
theorem kem_avx512 : Challenge.kem_avx512
def kem_avx512 : Prop := ∃ K, Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => MlKem.api K "avx512"
```

#### `Solution.kem_zen`

`lean/Solution.lean:77` and `lean/Challenge.lean:48–48`

```lean
theorem kem_zen : Challenge.kem_zen
def kem_zen : Prop := ∃ K, Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => MlKem.api K "zen"
```

#### `Solution.kem_neon`

`lean/Solution.lean:78` and `lean/Challenge.lean:49–49`

```lean
theorem kem_neon : Challenge.kem_neon
def kem_neon : Prop := ∃ K, Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => MlKem.api K "neon"
```

#### `Solution.kem_sha3`

`lean/Solution.lean:79` and `lean/Challenge.lean:50–50`

```lean
theorem kem_sha3 : Challenge.kem_sha3
def kem_sha3 : Prop := ∃ K, Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => MlKem.api K "sha3"
```

#### `Solution.kem_v2`

`lean/Solution.lean:80` and `lean/Challenge.lean:51–51`

```lean
theorem kem_v2 : Challenge.kem_v2
def kem_v2 : Prop := ∃ K, Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => MlKem.api K "v2"
```

#### `Solution.kem_apple`

`lean/Solution.lean:81` and `lean/Challenge.lean:52–52`

```lean
theorem kem_apple : Challenge.kem_apple
def kem_apple : Prop := ∃ K, Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => MlKem.api K "apple"
```

#### `Solution.dsa_avx2`

`lean/Solution.lean:82` and `lean/Challenge.lean:53–53`

```lean
theorem dsa_avx2 : Challenge.dsa_avx2
def dsa_avx2 : Prop := ∃ K, Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => MlDsa.api K "avx2"
```

#### `Solution.dsa_avx512y`

`lean/Solution.lean:83` and `lean/Challenge.lean:54–54`

```lean
theorem dsa_avx512y : Challenge.dsa_avx512y
def dsa_avx512y : Prop := ∃ K, Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => MlDsa.api K "avx512y"
```

#### `Solution.dsa_avx512`

`lean/Solution.lean:84` and `lean/Challenge.lean:55–55`

```lean
theorem dsa_avx512 : Challenge.dsa_avx512
def dsa_avx512 : Prop := ∃ K, Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => MlDsa.api K "avx512"
```

#### `Solution.dsa_zen`

`lean/Solution.lean:85` and `lean/Challenge.lean:56–56`

```lean
theorem dsa_zen : Challenge.dsa_zen
def dsa_zen : Prop := ∃ K, Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => MlDsa.api K "zen"
```

#### `Solution.dsa_neon`

`lean/Solution.lean:86` and `lean/Challenge.lean:57–57`

```lean
theorem dsa_neon : Challenge.dsa_neon
def dsa_neon : Prop := ∃ K, Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => MlDsa.api K "neon"
```

#### `Solution.dsa_sha3`

`lean/Solution.lean:87` and `lean/Challenge.lean:58–58`

```lean
theorem dsa_sha3 : Challenge.dsa_sha3
def dsa_sha3 : Prop := ∃ K, Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => MlDsa.api K "sha3"
```

#### `Solution.dsa_v2`

`lean/Solution.lean:88` and `lean/Challenge.lean:59–59`

```lean
theorem dsa_v2 : Challenge.dsa_v2
def dsa_v2 : Prop := ∃ K, Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => MlDsa.api K "v2"
```

#### `Solution.dsa_apple`

`lean/Solution.lean:89` and `lean/Challenge.lean:60–60`

```lean
theorem dsa_apple : Challenge.dsa_apple
def dsa_apple : Prop := ∃ K, Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => MlDsa.api K "apple"
```

#### `Solution.sha3_avx2`

`lean/Solution.lean:90` and `lean/Challenge.lean:61–61`

```lean
theorem sha3_avx2 : Challenge.sha3_avx2
def sha3_avx2 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => Sha3.api Is "avx2"
```

#### `Solution.sha3_avx512y`

`lean/Solution.lean:91` and `lean/Challenge.lean:62–62`

```lean
theorem sha3_avx512y : Challenge.sha3_avx512y
def sha3_avx512y : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => Sha3.api Is "avx512y"
```

#### `Solution.sha3_avx512`

`lean/Solution.lean:92` and `lean/Challenge.lean:63–63`

```lean
theorem sha3_avx512 : Challenge.sha3_avx512
def sha3_avx512 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => Sha3.api Is "avx512"
```

#### `Solution.sha3_zen`

`lean/Solution.lean:93` and `lean/Challenge.lean:64–64`

```lean
theorem sha3_zen : Challenge.sha3_zen
def sha3_zen : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => Sha3.api Is "zen"
```

#### `Solution.sha3_neon`

`lean/Solution.lean:94` and `lean/Challenge.lean:65–65`

```lean
theorem sha3_neon : Challenge.sha3_neon
def sha3_neon : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => Sha3.api Is "neon"
```

#### `Solution.sha3_sha3`

`lean/Solution.lean:95` and `lean/Challenge.lean:66–66`

```lean
theorem sha3_sha3 : Challenge.sha3_sha3
def sha3_sha3 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => Sha3.api Is "sha3"
```

#### `Solution.sha3_v2`

`lean/Solution.lean:96` and `lean/Challenge.lean:67–67`

```lean
theorem sha3_v2 : Challenge.sha3_v2
def sha3_v2 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => Sha3.api Is "v2"
```

#### `Solution.sha3_apple`

`lean/Solution.lean:97` and `lean/Challenge.lean:68–68`

```lean
theorem sha3_apple : Challenge.sha3_apple
def sha3_apple : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => Sha3.api Is "apple"
```

#### `Solution.kem_portable`

`lean/Solution.lean:98` and `lean/Challenge.lean:69–69`

```lean
theorem kem_portable : Challenge.kem_portable
def kem_portable : Prop := ∃ K, Port.Proved Port.library fun _ : Perm => MlKem.api K "portable"
```

#### `Solution.dsa_portable`

`lean/Solution.lean:99` and `lean/Challenge.lean:70–70`

```lean
theorem dsa_portable : Challenge.dsa_portable
def dsa_portable : Prop := ∃ K, Port.Proved Port.library fun _ : Perm => MlDsa.api K "portable"
```

#### `Solution.sha3_portable`

`lean/Solution.lean:100` and `lean/Challenge.lean:71–71`

```lean
theorem sha3_portable : Challenge.sha3_portable
def sha3_portable : Prop := ∃ Is, Sha3.Proper Is ∧ Port.Proved Port.library fun _ : Perm => Sha3.api Is "portable"
```

#### `Solution.enter`

`lean/Solution.lean:101` and `lean/Challenge.lean:77–78`

```lean
theorem enter : Challenge.enter
def enter : Prop := EntersX86 edge_x86 "fastpq_edge_enter_x86" ∧ EntersA64 edge_a64 "fastpq_edge_enter_dit" ∧
  EntersA64 edge_a64 "fastpq_edge_enter_dit_sb"
```

#### `Solution.leave`

`lean/Solution.lean:102` and `lean/Challenge.lean:79–81`

```lean
theorem leave : Challenge.leave
def leave : Prop := LeavesX86 edge_x86 "fastpq_edge_leave_sse2" clearedSse2 ∧ LeavesX86 edge_x86 "fastpq_edge_leave_avx2" clearedAvx2 ∧
  LeavesX86 edge_x86 "fastpq_edge_leave_avx512" clearedAvx512 ∧
  LeavesDit edge_a64 "fastpq_edge_leave_dit" ∧ LeavesNeon edge_a64 "fastpq_edge_leave_neon"
```

#### `Solution.fences`

`lean/Solution.lean:103` and `lean/Challenge.lean:83–88`

```lean
theorem fences : Challenge.fences
def fences : Prop :=
  (text edge_x86 "fastpq_edge_enter_x86").dropWhile (· != .v .ldmxcsr) = [.v .ldmxcsr, .s .mov, .s .lfence] ∧
  (∀ n ∈ ["fastpq_edge_leave_sse2", "fastpq_edge_leave_avx2", "fastpq_edge_leave_avx512"],
    ((text edge_x86 n).dropWhile (· != .s .lfence)).take 2 = [.s .lfence, .v .ldmxcsr] ∧ (text edge_x86 n).count (.v .ldmxcsr) = 1) ∧
  (text edge_a64 "fastpq_edge_enter_dit").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .dsb), .a (.barrier .isb)] ∧
  (text edge_a64 "fastpq_edge_enter_dit_sb").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .sb)]
```

#### `Solution.api`

`lean/Solution.lean:104` and `lean/Challenge.lean:96–96`

```lean
theorem api : Challenge.api
def api : Prop := ∀ A ∈ archs, (∀ K, Exposes A (MlKem.api K)) ∧ (∀ K, Exposes A (MlDsa.api K)) ∧ ∀ Is, Exposes A (Sha3.api Is)
```

#### `Solution.init`

`lean/Solution.lean:105` and `lean/Challenge.lean:97–97`

```lean
theorem init : Challenge.init
def init : Prop := ∀ e ∈ Sha3.initNames.zip Sha3.kinds, ∀ X Λ, Steady Text.init X Λ e.1 (Sha3.starting e.2)
```

#### `Solution.prepared`

`lean/Solution.lean:106` and `lean/Challenge.lean:98–99`

```lean
theorem prepared : Challenge.prepared
def prepared : Prop := ∀ A ∈ archs, ∀ B cpu, cpu < 2 ^ 32 →
  (∀ K, Offers A B cpu (MlKem.api K) → MlKem.Prepared A B cpu) ∧ ∀ K, Offers A B cpu (MlDsa.api K) → MlDsa.Prepared A B cpu
```

#### `Solution.hashing`

`lean/Solution.lean:107` and `lean/Challenge.lean:100–100`

```lean
theorem hashing : Challenge.hashing
def hashing : Prop := ∀ A ∈ archs, ∀ B cpu Is, cpu < 2 ^ 32 → Sha3.Proper Is → Offers A B cpu (Sha3.api Is) → Sha3.Hashes A B cpu Text.init
```

#### `Solution.modes`

`lean/Solution.lean:108` and `lean/Challenge.lean:102–104`

```lean
theorem modes : Challenge.modes
def modes : Prop :=
  ∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple, Port.library],
    ∀ F ∈ P.funcs, ∀ f ∈ enters ++ leaves, Top.names f F.2.body = false
```

#### `Solution.linking`

`lean/Solution.lean:109` and `lean/Challenge.lean:110–113`

```lean
theorem linking : Challenge.linking
def linking : Prop :=
  (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple], Top.Separate P) ∧
  Port.Distinct Port.library ∧
  ∀ files ∈ [Top.x86Files, Top.a64Files], (Top.reserved ++ files.flatMap (·.labels.map (·.1))).Nodup
```

#### `Solution.reading`

`lean/Solution.lean:110` and `lean/Challenge.lean:122–130`

```lean
theorem reading : Challenge.reading
def reading : Prop := ∀ e ∈ [
    ("narrow:domain", Source.avx2, Text.avx2), ("narrow:domain", Source.avx512y, Text.avx512y), ("narrow:domain", Source.avx512, Text.avx512),
    ("narrow:domain", Source.zen, Text.zen), ("narrow:domain", Source.neon, Text.neon), ("narrow:domain", Source.sha3, Text.sha3),
    ("narrow:domain", Source.v2, Text.v2), ("narrow:domain", Source.apple, Text.apple), ("narrow:domain", Source.portable, Text.portable),
    ("narrow:domain", Source.keccak_portable, Port.keccakText), ("narrow:domain", Source.kem_portable, Port.kemText),
    ("narrow:domain", Source.dsa_portable, Dsa.Portable.dsaText), ("narrow:domain", Source.dsa_sample_portable, Port.sampleText),
    ("narrow:domain", Source.wipe_portable, Port.wipeText), ("narrow:domain narrow:cpu", Source.init, Text.init),
    ("narrow:domain narrow:cpu narrow:calls", Source.api_x86, Text.apiX86), ("narrow:domain narrow:cpu narrow:calls", Source.api_a64, Text.apiA64)],
  NistP.Read.program e.1 e.2.1 = some e.2.2
```

#### `Solution.watched`

`lean/Solution.lean:115` and `lean/Challenge.lean:117–117`

```lean
theorem watched : Challenge.watched
def watched : Prop := ∀ p ∈ Top.x86Files ++ Top.a64Files, Watched p ∧ ∀ i ∈ p.code, Plain i
```

#### `Solution.executes`

`lean/Solution.lean:116` and `lean/Challenge.lean:134–134`

```lean
theorem executes : Challenge.executes
def executes : Prop := Top.objects.map (·.1) = Top.x86Files ++ Top.a64Files ∧ ∀ x ∈ Top.objects, Executes x ∧ Barriers x
```

#### `Solution.fetched`

`lean/Solution.lean:117` and `lean/Challenge.lean:135–135`

```lean
theorem fetched : Challenge.fetched
def fetched : Prop := ∀ (B : Build) E κ, (∀ p ∈ B.asm, p ∈ Top.x86Files ++ Top.a64Files) → B.Runs E κ → B.Fetched Top.objects E κ
```

#### `Solution.edges`

`lean/Solution.lean:118` and `lean/Challenge.lean:136–136`

```lean
theorem edges : Challenge.edges
def edges : Prop := ∀ x ∈ Top.objects, Edge.LeafFetched x
```

#### `Solution.moves`

`lean/Solution.lean:119` and `lean/Challenge.lean:137–137`

```lean
theorem moves : Challenge.moves
def moves : Prop := ∀ x ∈ Top.objects, Moves x
```

#### `Solution.frames`

`lean/Solution.lean:120` and `lean/Challenge.lean:142–145`

```lean
theorem frames : Challenge.frames
def frames : Prop :=
  (∀ e ∈ [("avx2", Text.avx2), ("avx512y", Text.avx512y), ("avx512", Text.avx512), ("zen", Text.zen), ("neon", Text.neon), ("sha3", Text.sha3),
    ("v2", Text.v2), ("apple", Text.apple)], Frames.Below (Top.linked e.2) (fun _ => 528) e.1 (Text.cleared.map Frames.promised)) ∧
  Frames.Below Port.library (fun _ => 128) "portable" Text.cleared
```

#### `Solution.depth`

`lean/Solution.lean:121` and `lean/Challenge.lean:148–150`

```lean
theorem depth : Challenge.depth
def depth : Prop := ∀ P outside d X Λ g, Frames.Fits P outside d → (∀ f a m r m', X f a m = some (r, m') → Frames.sizes m' = Frames.sizes m) →
  Frames.Unused g P → ∀ f a m e m' l, f ≠ g → Ev P X Λ (.call f a) #[] m e #[] m' l → ∃ l', l.Sublist l' ∧
    Ev (Frames.probed g P) (Frames.gauged g X outside ((Frames.sizes m).sum + d f)) Λ (.call f a) #[] m e #[] m' l'
```

#### `Solution.calls`

`lean/Solution.lean:122` and `lean/Challenge.lean:151–152`

```lean
theorem calls : Challenge.calls
def calls : Prop := (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen], CallsRoutines Top.x86Files P) ∧
  (∀ P ∈ [Text.neon, Text.sha3, Text.v2, Text.apple], CallsRoutines Top.a64Files P) ∧ CallsRoutines [] Port.library
```

#### `Solution.stack_x86`

`lean/Solution.lean:123` and `lean/Challenge.lean:153–154`

```lean
theorem stack_x86 : Challenge.stack_x86
def stack_x86 : Prop := (∀ p ∈ Top.x86Files, ∀ f, routineName f → FramedRoutine p false f) ∧
  (∀ f ∈ Edge.x86Names, FramedEdge Code.edge_x86 false f) ∧ FramedCopy Code.edge_x86 false "fastpq_edge_copy_avx2"
```

#### `Solution.stack_a64`

`lean/Solution.lean:124` and `lean/Challenge.lean:155–156`

```lean
theorem stack_a64 : Challenge.stack_a64
def stack_a64 : Prop := (∀ p ∈ Top.a64Files, ∀ f, routineName f → FramedRoutine p true f) ∧
  (∀ f ∈ Edge.a64Names, FramedEdge Code.edge_a64 true f) ∧ FramedCopy Code.edge_a64 true "fastpq_edge_copy_neon"
```

#### `Solution.left_avx2`

`lean/Solution.lean:125` and `lean/Challenge.lean:160–160`

```lean
theorem left_avx2 : Challenge.left_avx2
def left_avx2 : Prop := Build.Tidy ⟨false, Top.avx2Asm, Text.avx2⟩ "avx2"
```

#### `Solution.left_avx512y`

`lean/Solution.lean:126` and `lean/Challenge.lean:161–161`

```lean
theorem left_avx512y : Challenge.left_avx512y
def left_avx512y : Prop := Build.Tidy ⟨false, Top.avx512yAsm, Text.avx512y⟩ "avx512y"
```

#### `Solution.left_avx512`

`lean/Solution.lean:127` and `lean/Challenge.lean:162–162`

```lean
theorem left_avx512 : Challenge.left_avx512
def left_avx512 : Prop := Build.Tidy ⟨false, Top.avx512Asm, Text.avx512⟩ "avx512"
```

#### `Solution.left_zen`

`lean/Solution.lean:128` and `lean/Challenge.lean:163–163`

```lean
theorem left_zen : Challenge.left_zen
def left_zen : Prop := Build.Tidy ⟨false, Top.zenAsm, Text.zen⟩ "zen"
```

#### `Solution.left_neon`

`lean/Solution.lean:129` and `lean/Challenge.lean:164–164`

```lean
theorem left_neon : Challenge.left_neon
def left_neon : Prop := Build.Tidy ⟨true, Top.neonAsm, Text.neon⟩ "neon"
```

#### `Solution.left_sha3`

`lean/Solution.lean:130` and `lean/Challenge.lean:165–165`

```lean
theorem left_sha3 : Challenge.left_sha3
def left_sha3 : Prop := Build.Tidy ⟨true, Top.sha3Asm, Text.sha3⟩ "sha3"
```

#### `Solution.left_v2`

`lean/Solution.lean:131` and `lean/Challenge.lean:166–166`

```lean
theorem left_v2 : Challenge.left_v2
def left_v2 : Prop := Build.Tidy ⟨true, Top.v2Asm, Text.v2⟩ "v2"
```

#### `Solution.left_apple`

`lean/Solution.lean:132` and `lean/Challenge.lean:167–167`

```lean
theorem left_apple : Challenge.left_apple
def left_apple : Prop := Build.Tidy ⟨true, Top.appleAsm, Text.apple⟩ "apple"
```

#### `Solution.cleared`

`lean/Solution.lean:133` and `lean/Challenge.lean:169–170`

```lean
theorem cleared : Challenge.cleared
def cleared : Prop := ∀ A ∈ archs, ∀ k ∈ Text.cleared, ∀ X Λ m e n l r,
  Run A.text X Λ (.call Api.clear [.int k.2]) #[] m e #[] n l r → r = [.replicate (1024 * k.2) (.byte 0)]
```

#### `Solution.fips202`

`lean/Solution.lean:134` and `lean/Challenge.lean:176–182`

```lean
theorem fips202 : Challenge.fips202
def fips202 : Prop := Keccak.permutation = KECCAK_p 1600 24 ∧ functions = Functions.text ∧
  (∀ [Perm], ∀ k ∈ Sha3.kinds, ∀ M, (∀ d, ∀ n ≤ d, Sha3.output k M n = (Sha3.output k M d).take n) ∧ ∀ j,
    (Keccak.lanes ((Sha3.output k M (k.1 * j + k.1)).drop (k.1 * j))).take (k.1 / 8) = (Hash.states (k.1, .ofNat 8 k.2, M) j).take (k.1 / 8)) ∧
  ∀ M, let m := bitsOfBytesLsb M
  Sha3.output Sha3.kinds[0] M 28 = bytesOfBitsLsb (n := 28) (SHA3_224 m) ∧ Sha3.output Sha3.kinds[1] M 32 = bytesOfBitsLsb (n := 32) (SHA3_256 m) ∧
  Sha3.output Sha3.kinds[2] M 48 = bytesOfBitsLsb (n := 48) (SHA3_384 m) ∧ Sha3.output Sha3.kinds[3] M 64 = bytesOfBitsLsb (n := 64) (SHA3_512 m) ∧
  ∀ n, Sha3.output Sha3.kinds[4] M n = bytesOfBitsLsb (SHAKE128 m (8 * n)) ∧ Sha3.output Sha3.kinds[5] M n = bytesOfBitsLsb (SHAKE256 m (8 * n))
```
