# Lean 4 claim-vs-proven audit of 000011-bitcoin-upgrade

**Verdict.** All 21 advertised Lean propositions typechecked, and Lean's kernel replayed all 76 local modules. Each solution theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. I found no counterexample to an exported theorem. The strongest qualification is that the contract result transfers a payout floor to all admissible runs, even if the chosen protocol admits none after disabling. I verified that distinction in Lean, along with a small request-count discrepancy and a test-data parser issue.

| Question | Audit result |
|---|---|
| What is solid? | The conditional safety results, sharing reductions, finite many-key bounds, byte-level correspondence with the oracle model, and decisional second-preimage results stated in `lean/Challenge.lean`. |
| What still requires judgment? | The meaning of the games, their connection to SHA-256, signatures, real nodes, external code and larger channels. `SOUNDNESS.md` distinguishes these boundaries well. |
| What should change? | State existence separately for intended contracts, qualify the one-call wording, and reject malformed vector fields. The supplied vector files pass the format check. |
| What was rerun? | A source scan, offline Lake build, 21 explicit type matches, 231 axiom inspections, Lean kernel replay, four focused Lean checks and independent checks of the sharing digest tables and CSV structure. |

**Source root** `<repo>/notes/000011-bitcoin-upgrade`  
**Repository commit** `a9d52cd52f439085d5bcb306a8c318cd258878e9`  
**Output root** `<audit_root>/megaswarm/000011-bitcoin-upgrade/results/`

Paths without a leading slash identify files under the source root, except for linked audit artifacts, which are relative to this report. Line numbers are one-based. [sources.tsv](sources.tsv) records the full paths, line counts, SHA-256 checksums and imports of every local Lean file. [declarations.tsv](declarations.tsv) is a source index. The last section reproduces the solution declarations and their full proposition bodies.

I reviewed the supplied sources and their formal claims. I did not rerun `check.sh full`, the native vector executable, other kernels, mutation campaigns or external reference implementations. Reported implementation results and paper estimates are identified as such. The source tree stayed untouched. `git status --porcelain -- .` in the note produced no output.

## Verified limits and discrepancies

### 1. The timing theorems allow vacuous safety for a particular protocol

**Scope limit, with a Lean counterexample to a stronger reading.** A payout guarantee for every admissible run does not supply an admissible run. This matters if a reader interprets “keeps a contract's guarantee” (`SOUNDNESS.md:5,73–75`, `appendices/a-channel.md:26–34`) to include continued executability.

`lean/Spec/Cover.lean:19–48` lets a protocol choose an arbitrary `consistent` predicate on the complete outline. `Legal.consistent` enforces it at lines 91–92. `Disabled` requires both legality and the cutoff at lines 199–203. `Safe` at line 207 is a universal implication. None of the premises in `lean/Challenge.lean:22–35` asserts existence of a disabled run. The proof at `lean/Proof/Cover.lean:112–138` starts from such a run, derives settlement times, takes the matching unswitched outline from `Covered.harmless` and applies the old guarantee.

[CoverScope.lean](CoverScope.lean) imports the original `Spec.Cover` definitions. In lines 8–35 the party relies on one transaction, called at zero, with both a usual and a PQC witness. The protocol also requires an unrelated ECC-only transaction in block one. Lines 37–53 prove there is a legal, timely unswitched run. Lines 55–71 prove coverage for every legal run. At cutoff zero with zero additional validity, the unrelated transaction would require a witness that is simultaneously PQC and ECC-only (lines 73–78). Lines 81–86 prove the premises of `cover_no_notice` with `x = Δ = D = 1`, the absence of any disabled run, and even `Safe P 2 d 1 d.c` although the protocol's payout is always one.

This artificial consistency rule demonstrates exactly what the type permits. It gives no losing run and refutes no exported proposition. The note discloses the modeling boundary (`SOUNDNESS.md:141,158–159`) and supplies positive examples (`lean/Witness/Cover.lean:171–182`, `lean/Witness/Chain.lean:159–166`). It does not explicitly flag the general existence issue. For a deployment claim, prove existence for each intended scenario separately. A strategy claim also needs causality of the decisions made from the outline. The fields at `lean/Spec/Cover.lean:38–48` have no prefix-invariance premise.

### 2. “One request” needs a qualification

**Minor prose discrepancy.** `lean/Challenge.lean:50–51` says one key request for each request, and `appendices/f-sharing.md:33` uses the same count. The cost clause at `lean/Challenge.lean:56–57` preserves an upper bound. `lean/Spec/Sharing.lean:250–255` filters descriptions locally, and `lean/Proof/Sharing.lean:100–109` correctly says “at most one”.

[RequestScope.lean](RequestScope.lean) lines 5–16 construct a description with both flags set (`0x30`), prove it fails `Fits` (`lean/Spec/Sharing.lean:73–83`), and show for every key and message function that the response is `.pure (none, [])`. The underlying key gets zero calls. For a fitting request there is one forwarded call even if the key itself then refuses. The distinction does not affect the reduction or the wording of `SOUNDNESS.md:82`. A precise formulation is “at most one key call per request, exactly one when all descriptions fit.”

### 3. The vector reader silently drops an odd trailing hex digit

**Test harness issue with no effect found on the shipped rows.** `lean/Test/Vectors.lean:37–42` consumes two characters per step and returns an empty list for the remaining zero or one. Lines 89–102 use that parser for the verifier and signing CSVs. [CsvScope.lean](CsvScope.lean) lines 3–6 check the actual imported parser on `"ab"` and `"abc"`. Both give the same one-byte value. This concerns test data ingestion only. [csvcheck.py](csvcheck.py) checked the fields consumed by the runner in every row of `scripts/vectors/verify.csv:2–157`, `scripts/vectors/verify_long.csv:2–11` and `lean/Test/sign.csv:2–9`. All supplied hex fields were even-length lowercase hex, the expected verdict tokens were valid and all numeric fields had decimal syntax. Reject malformed fields explicitly if this harness is reused. `SOUNDNESS.md:14,165` limits the empirical claims to tests and does not discuss this parser behavior.

### Proof simplification

[Short.lean](Short.lean) lines 5–8 prove the statement of `Upgrade.Cover.Run.outline_unswitch` (`lean/Proof/Cover.lean:194–206`) in three tactic lines. After unfolding and extensionality, exchanging the existential witnesses lets `split_ifs` and `simp` close both cases. It does not invoke the original lemma. This is a local simplification. I found no comparable shortcut that dispenses with the timing induction, encoding argument or probability proofs behind the main exports.

## What Lean proves

All file references below use the source root above. The exact declarations and full quantified propositions appear at the end, including type classes, cost predicates and argument order. `lean/claims.txt:1–22` selects the challenge/solution pair and the witnesses. `lean/Challenge.lean:10–13` introduces the naming convention. A short theorem body in `lean/Solution.lean` often delegates to a substantial lemma.

### A. Conditional contract safety

| Export in `Upgrade.Solution` | What the conclusion depends on | Proof in `lean/Proof/Cover.lean` |
|---|---|---|
| `cover_notice` | Covered, ordered dependencies, baseline allowance Δ, announcement by cutoff, at least Δ−1 notice, no replacement, exclusive first ECC witness, shield | 142–160 |
| `cover_no_notice` | Same structural premises, baseline allowance D with 2Δ ≤ D+1, eviction at cutoff, no replacement, switch at cutoff | 162–169 |
| `cover_replacement` | Baseline allowance Δ+k, cutoff a+n, Δ ≤ n+k+1, replacement enabled, exclusive first PQC witness, shield | 171–189 |
| `cover_second_part` | Ability to make usual witnesses plus legality and discretion for the given run yield an unswitched legal run with identical outline | 194–264 |

`lean/Spec/Cover.lean:52–62,76–103` defines completion, settlement by the transaction or a conflict including an ancestor's conflict, knowledge and legal sends. `Ordered` requires well-founded ancestry and timely reliance on unsettled ancestors (113–116). `Covered` already includes both unaided PQC construction and preservation of the outline (119–122). Its second field is a strong simulation premise. The fourth export establishes it one run at a time given the once-only, preimage and whole-transaction conditions (109–110,125–133). It does not establish the first field. `Guarantees` assumes an original payout floor and permits extended time for transactions pending at a single height (137–139). `Alone` constrains the first possible spend of a given witness class (142–144).

The six node clauses in `lean/Spec/Cover.lean:164–188` prescribe origin, acceptance, retention, eviction, rivals and conditional confirmation. Confirmation is a progress assumption. The proof derives when it applies (`lean/Proof/Cover.lean:34–88`). Switching and retransmission are prescribed (`lean/Spec/Cover.lean:190–203`). The result transfers a lower bound, without comparing collected fees or proving equality of all available outcomes. The witnesses at `lean/Witness/Cover.lean:217–295` and `lean/Witness/Rival.lean:136–151` illustrate why dropped conditions matter.

### F. Shared signatures

`sharing_authorizes` (`lean/Challenge.lean:52–57`, `lean/Solution.lean:25–26`) is a probability inequality for a particular reduction. A check on an unsupplied description under a finally guarded key has probability bounded by the sum of a fresh-message forgery event and an explicit collision event. `sha` and `verify` are parameters. The world chooses state, responses and guarded keys. Only successful key responses enter the log (`lean/Spec/Sharing.lean:219–265`). If no key is guarded then the unauthorized event is empty. There are substantive examples with a guarded key (`lean/Witness/Sharing.lean:58–63,137–199`).

The statement operates on signed descriptions (`lean/Spec/Sharing.lean:59–98`) with the chosen sighash modes. It does not require approval of every field of the transaction. Reference parsing, list membership and key checks are explicit (143–183). `lean/Proof/Encoding.lean:98–118,198–205` and `lean/Proof/Sharing.lean:8–22,32–98` relate equality on hashed strings, successful calls and the probability bound. The reduction preserves weighted oracle-call upper bounds, excluding local computation such as the pair search at `lean/Spec/Sharing.lean:213–215,271–274`.

`sharing_malleability` (`lean/Challenge.lean:61–67`, `lean/Solution.lean:27–28`) is a deterministic disjunction. Either the transactions coincide, a passing site is not genuine under the issuance data, or two distinct listed strings have equal digests. `lean/Spec/Sharing.lean:278–318,321–360` requires fixed curve widths, the same sites, distinct original outpoints, issued and passing originals, fitting requests, once-only issuance, no unused relevant descriptions, unique record location, and separation by site or an elliptic-curve part. A `Variant` preserves non-witness data, parsed leaves and elements outside the designated arguments. `lean/Proof/Malleability.lean:156–173` proves equality in the remaining case. `lean/Witness/Malleability.lean:157–185,220–230` gives positive instances. Unforgeability and collision resistance are needed to interpret the alternatives as unlikely.

### G. The many-key game and the SHRINCS instance

The family result is conditional on structure, not on a postulated bound on success. `lean/Spec/Scheme.lean:17–61` specifies finite domains, injective message binding for a fixed use and roots, and the verification data. Its constructors separate seven oracle input forms (69–95). The verifier checks supplied values, padding, counters, layers and roots (162–194). `lean/Spec/ManyKeys.lean:28–54` makes the remaining requirements proof fields of `Key`. They include a decreasing rank, unique PRF positions, chain structure, digit order, path and root compatibility, and agreement between revealed and read positions. An arbitrary signature implementation cannot be substituted merely by naming it.

- `many_keys` and `many_keys_quantum` (`lean/Challenge.lean:76–93`, `lean/Solution.lean:33–36`) quantify over a finite key index type, an inhabited finite value type, and a nonempty draw space for every key. Each stateful randomizer and digest domain has at least as many elements as the value domain. The quantum theorem also requires this of the stateless randomizer. The bounds include the probability of any stateless search being abandoned. The quantum middle term is the inverse square root of the value-domain size, giving the displayed power of two for 128-bit values. See `lean/Proof/ManyKeys.lean:143–176` and `lean/Proof/ManyKeysQuantum.lean:155–204`.
- Each key world contains a seed map and a table. The joint world is drawn uniformly (`lean/Spec/ManyKeys.lean:66–74,197–207`). Separate tables represent distinct public seeds. Deterministic signing searches a finite list, with an optional result (89–111). The newest-first history records even failed calls (133–153,200–202). A stateless call consumes count, and a stateful position must be live and unused. Seed demands are permitted, but a winning key must be undemanded and the exact message/signature pair unissued (209–212). The verification calls count toward the budget via `play` and `qplay` (183–195,220–229). `lean/Witness/Cost.lean:73–95` bounds the extra verification queries for the concrete instance.
- `Draw` is a function from `Fin limit` into usable digests (`lean/Spec/ManyKeys.lean:163–171`). A zero limit permits the empty function, while a positive limit requires a usable digest. The exposure is a covered fraction plus a reciprocal domain size. `eps` averages a maximum with a floor of two over the value cardinality. `sigma` ranges only over keys having both usable and unusable digests (231–237). Thus the lower half of `shrincs_eps` comes from the definition (`lean/Proof/Shrincs/Family.lean:33–34`, `lean/Proof/Shrincs/Eps.lean:81–84`). It is no lower bound on actual forgery probability. The upper half uses a separate moment calculation (`lean/Proof/Shrincs/Moments.lean:100–103`, `lean/Proof/Shrincs/Eps.lean:26–93`).
- `shrincs_eps`, `shrincs_many_keys` and `shrincs_many_keys_quantum` (`lean/Challenge.lean:97–115`, `lean/Solution.lean:38–43`) use unpruned stateless layers, one try, a limit of 2^40 and arbitrary stateful trees. `lean/Spec/Shrincs.lean:7–68,90–96` constructs the proof fields and supplies the usable-digest and nonempty-draw proofs. `lean/Proof/Shrincs/Family.lean:8–31` and `lean/Proof/Shrincs/Eps.lean:95–122` remove the search terms. General pruning belongs to the family framework. The numerical specialization does not automatically transfer. `lean/Witness/Shrincs.lean:27–33,42–72` exhibits specific live trees, pruning and the finite-key example.
- `shrincs_addresses` proves injectivity of `Tw.address` into six natural-number fields (`lean/Spec/Shrincs/Scheme.lean:29–60`, `lean/Proof/Shrincs/Family.lean:38–42`). Packing every concrete SHA-256 input and proving independence is outside this type. `shrincs_verifier` gives an equivalence on bytes and uniqueness **among accepted structured signatures**. `shrincs_signer` identifies the public roots, stateless responses below the limit, and optional stateful responses at live unused positions (`lean/Challenge.lean:121–138`, `lean/Solution.lean:45–54`, `lean/Proof/Shrincs/Wire.lean:57–119`, `lean/Proof/Shrincs/Sign.lean:77–139`). Messages have context length at most 255 and message length at most a universally quantified finite n (`lean/Spec/Shrincs/Scheme.lean:122–135`).
- The oracle table replaces the hash functions in `lean/Spec/Shrincs/Reference.lean:1–6,30–78`. The stateful implementation is a Lean transcription (82–160). Its counter search can return `none`. Successful issuance implies verification by `Upgrade.ManyKeys.Key.answer_verifies` (`lean/Proof/Shrincs/Correct.lean:5–7,112–122`). `lean/Witness/Bytes.lean:45–51` concerns exhaustion of the search. The numerical failure probability in `SOUNDNESS.md:172` is outside these exports. Live positions are a real condition, since `Place.const` is permitted (`lean/Spec/Shrincs/Build.lean:53–57,83–87`). No claim requires every supplied tree to have a live leaf.

### H. Decisional second preimages

`lean/Spec/Dspr.lean:11–40,44–84` draws a uniform table and a hidden seed, tracks answered tweaks, targets and revelation, charges direct queries and leaves collection requests free. A target must belong to the eligible set D and use a previously unrequested tweak. Ordinary requests under a targeted tweak and requests after revelation are refused. Direct queries remain available. Being lone is relative to D for that seed and tweak. An absent or invalid claim contributes to neither right nor wrong probability.

| Export | Exact scope of the result | Supporting proof |
|---|---|---|
| `dspr_classical` | N = card Y ≤ card D, nonempty S and Y, finite types, path budget q. R−W ≤ (q+1)/N, with R ≤ W when q+1 ≤ 0.3N. | `lean/Proof/DsprClassical.lean:233–258` |
| `dspr_quantum` | Also N ≥ 32 and card S ≥ N. R−W ≤ 32q²/N. | `lean/Proof/DsprQuantum.lean:287–332` |
| `dspr_bit_form` | For a target and bit, the advantage defined here equals max(0, R−W) for the translated claims. No size or cost inequality is needed for the identity. | `lean/Spec/DsprForms.lean:10–37`, `lean/Proof/DsprForms.lean:11–25` |
| `dspr_row_classical` and `dspr_row_quantum` | Respectively (2q+1)/N and 32(q+1)²/N. Both require card D ≥ N. The quantum row requires card S ≥ N and handles small N separately. | `lean/Proof/DsprForms.lean:27–55` |
| `dspr_keys_classical` and `dspr_keys_quantum` | Separate DM game with one random message per key, card M ≥ N, nonempty M and Y. Same two classical conclusions. Quantum 16q²/N with N ≥ 32. | `lean/Spec/DsprForms.lean:40–79`, `lean/Proof/DsprForms.lean:66–103`, `lean/Proof/DsprKeysQuantum.lean:63–91` |

`SOUNDNESS.md:42` gives joint sufficient conditions. The classical Lean theorem uses weaker cardinality premises. The quantum row helper at `lean/Solution.lean:62–63` takes a proof as input and line 70 supplies the theorem proved at 68–69. There is no unresolved hypothesis. Neither the bit identity nor the estimates formally identify the model with an external paper. This is explicit at `SOUNDNESS.md:44–46,154` and `lean/README.md:46–53`.

## Assumptions and disclosure

The note makes a useful distinction between a proposition checked by Lean, a search checked by a program, tests and paper reasoning (`SOUNDNESS.md:18–29`). The A-numbers describe both model definitions and assumptions needed to apply results. They are not additional Lean axioms.

| Source | What must be accepted or established separately | Assessment |
|---|---|---|
| `SOUNDNESS.md:128–130,176`, A1–A3 | Ideal independent hash/PRF tables, distinct public seeds, uniform independent secrets, deterministic signing in G, classical signing calls, one-time state discipline and limits. | Explicit. The table model encodes many of these choices. Transferring them to real hashes, wallet recovery, phrase entropy or storage needs a separate argument. |
| `SOUNDNESS.md:69,131–132,179`, A4–A5 | Ideal signatures and locks, chain finality, relay, fees, confirmations, cutoff and timing. No reorgs or running out of stateful keys in Lean. | Explicit. The rules assume particular node behavior. No policy implementation is verified. Existence caveat in finding 1. |
| `SOUNDNESS.md:133,180`, A6 | The forgery and collision terms must be small. The signer computes each listed sighash. | Explicit. The statement is parameterized and admits even ineffective protection. |
| `SOUNDNESS.md:134–136,178`, A7–A9 | AES advantages and admissible-pair restriction, randomized signing, further quantum premises, heuristic ideal-cipher estimates and validity of cited reductions. | Explicit for the paper claims. There is no NAEST theorem in this note's Challenge. |
| `SOUNDNESS.md:137,182`, A10 | Chosen encodings and relative check prices, including 7.4 and 122 in the cost model. | Explicit numerical assumptions. Machine timings and search minima are limited to the setup tried. |
| `SOUNDNESS.md:141–147`, T1–T7 | Adequacy of the statements and paper proofs, small models, numerical evaluators, implementations, platform, reference versions, Lean kernel, Mathlib and sibling definitions. | Explicit. A clean axiom list cannot establish fidelity of a game or completeness of a test suite. |

The imported classical program model has return, query and sampling constructors, including arbitrary probability mass functions. `Cost` requires a budget on every branch (`../000005-pq-voprf/lean/Sylvanite/Spec/Oracle.lean:24–28,48–59,72–79`). The quantum register has finite basis and finite query support. Instruments have a completeness condition, and basis permutations have read and location restrictions (`../000005-pq-voprf/lean/Sylvanite/Spec/Quantum.lean:16–43`). The program charges a superposition query once and an instrument zero, using `den` for semantics (74–112). No running-time guarantee follows. `lean/README.md:7–13` explains the finite tables and the lack of a second library comparison for the quantum model. `lean/lakefile.toml:5–17,24–30` identifies Mathlib, Sylvanite and the standards notes.

The missing composition steps are especially clear in `SOUNDNESS.md:111–122`. The family-to-bytes bridge is formal. Correspondence with external binaries is test-based. No theorem connects Appendix G directly to the world in F or implements the ideal signatures in A. The derived keys, larger channels, real hashes, hardware and the use of cited FAEST results retain their own evidence requirements. The four principal “proved” headings at `SOUNDNESS.md:3–12` are supported at the model level.

## Claim inventory

The left column identifies every claim row in `SOUNDNESS.md` by its exact line. The right column classifies the note's evidence. “Lean” means the corresponding formal claims passed this audit. Other rows report the author's evidence and retain its limitations. I did not independently evaluate attack costs, reproduce attacks or certify paper-only reductions.

| Line | Claim | Evidence |
|---|---|---|
| 35 | Strong unforgeability bound for a finite family satisfying five conditions, plus abandonment | Lean G |
| 36 | Deterministic SHRINCS instantiates the family and matches the modeled byte algorithms | Lean G, FIPS definitions and transcription |
| 37 | Separate concrete SHA-256 input domains implement the oracle split | Paper |
| 38 | Implementation trace follows the specified hash-call behavior | Test with reduced key |
| 39 | Unpruned ε upper bound and its two consequences | Lean G |
| 40 | Query thresholds for 2^27 keys and for wallets with shorter phrases | Calculation and paper extension |
| 41 | Claimed proximity of generic search to the classical bound | Heuristic and calculation |
| 42 | Classical and quantum target-count-independent DSPR bounds | Lean H |
| 43 | Bit advantage, table row and DM-DSPR estimates | Lean H |
| 44 | SPHINCS+ Conjecture 16, Construction 6 and SM-PRE implications | Paper |
| 45 | One-key numerical estimates from Kudinov's analysis | Calculation from cited result |
| 46 | Byte agreement with corrected padding | Test |
| 47 | Owner's two-message signature scenario | Estimate and short-hash test |
| 53 | Risk of sharing a seed between pruned and unpruned signing | Selected trials and calculated median |
| 54 | Pruning-specific derivation puts both keys within the model | Paper and test |
| 55 | Signing cost under fixed or host-chosen roots | Estimates and reduced test |
| 56 | Classical host coin-flip bound for one unpruned key | Paper, ROM |
| 57 | Quantum host claim for a restricted single key | Sketch via cited proof |
| 58 | Classical observer bound with checked stateful signing and device failures | Paper, four additional premises |
| 59 | Checks in the coin-flip protocol prevent particular failures | Tests and extrapolation |
| 60 | Classical and quantum unlinkability bounds for backup addresses outside backup spends | Paper, idealized wallet game |
| 61 | Coverage of backup faults by wallet checks | Test |
| 62 | New-sighash hybrid forgery implies failure of a correct isolated component | Paper |
| 63 | Component replacement, nonce and state isolation in hybrids | Paper and tests |
| 64 | Expected outcomes of the 166 verifier vectors | Three-verifier tests |
| 65 | Main 156 vectors detect 34 handwritten faults | Mutation tests |
| 73 | Δ−1 notice with shield and exclusive ECC witness | Lean A |
| 74 | 2Δ−1 allowance with immediate eviction | Lean A |
| 75 | Replacement tradeoff between notice and extra allowance | Lean A |
| 76 | Discretion conditions suffice for the outline part of cover | Lean A |
| 77 | No channel loss for the specified cutoff policies | Bounded model search |
| 78 | Key reuse requires rollback under the state rules | Search up to four commitments |
| 79 | One message per derived key and extension of G | Paper and template tests |
| 80 | A protected spendable output permits Tripwire opt-out under removal-only disabling | Paper and tests |
| 81 | Delay D gives D−r−m notice and the stated shortfall allowance | Paper and 5,040 cases |
| 82 | Unauthorized check bounded by forgery plus collision | Lean F, ROM figures on paper |
| 83 | Rigidity of checked arguments subject to issuance, uniqueness and separation | Lean F, fixed list of checks |
| 84 | No reported violation in one million transaction mutations | Model-validator tests |
| 85 | Proposed charges keep unshared block checks within 80,000 Taproot checks | Cost model and paper |
| 86 | Nonce, push encoding, wrong-leaf key and caching hazards | Paper, three tested |
| 87 | Payment weights, block capacity and channel costs | Calculation |
| 88 | P-521 and large-item script times | One-core measurement |
| 94 | NAEST variant new-message bound with public X and no wallet keys | Paper, ROM/QROM |
| 95 | Address unlinkability under hidden uniform secrets | Paper, ROM/QROM |
| 96 | Simulation-soundness and zero-knowledge bounds for the changed relation | Adapted paper argument |
| 97 | Ideal-cipher terms in the NAEST estimates | Paper, cited results |
| 98 | Reported thresholds for different wallet counts, signing limits and address choices | Heuristic numerical inputs |
| 99 | Two implementation changes exposing FAEST secrets | Reported tests |
| 100 | Witness-independent offset removes order dependence | Sketch and test |
| 101 | Published SHRINCS and FAEST bound thresholds | Calculation from citations |
| 102 | FAEST signatures match the reference | 1,012 tested cases |
| 103 | Comparative sizes, runtimes and smallest sets found | Search and measurement |

### Additional README claims and qualifications

- `README.md:5–15,19–21` describes the proposed Merkle leaves, hybrid conjunction, one extra backup hash, 5,777-byte stateless signature, shorter stateful mode, the need for accurate state, and exit risk if only the ECC path was pre-signed. These motivate the design. The formal payout theorem assumes coverage.
- `README.md:25–37` argues that permanent hybrids make the Tripwire optional, reports a roughly sixfold spending-cost difference, and explains why the owner must authenticate the immediately usable backup. The wallet rules address ownership, privacy, recovery and testing.
- `README.md:41–49,105–108` warns about unknown key types, the 520-byte limit and a projected tenfold hashing increase. It estimates about 4,700 versus at most 3,400 versus just over 300 payments per block, argues a later soft fork cannot cheapen existing leaves, and reports about 90% savings in a 20-input example. The sharing theorem is about authorization. Costs and upgrade policy have separate evidence.
- `README.md:53–57,63–69` discusses many wallets, the 24-word recommendation, pruning, the 2019 conjecture, constrained parameter search, FAEST comparison and interoperability, watch-only addresses and implementation pitfalls. “Nearly as hard as brute force” combines a model bound with a heuristic comparison (`SOUNDNESS.md:35,39–41`). The 24-word prescription depends on the paper's seed model (`appendices/g-many-keys.md:162–170`). The comparison of signing and verification times is empirical. The signers disclose timing and secret-erasure limitations.
- `README.md:71–79` and `lean/README.md:48–53` distinguish the four formal topics from other consequences. `SOUNDNESS.md:165–172,181–197` adds implementation agreement, finite search bounds, examples, negative controls and mutation results. These include the reported nine padded-buffer survivors and 149 surviving verifier changes among 1,545. They do not prove equivalence on every input. The channel search covers four updates, one HTLC per direction, Δ in {2,3,4}, and initial peer balances in {0,1,2}. The unrestricted channel, fee and reorganization cases are explicitly excluded (`SOUNDNESS.md:118,159,179`).

## Reproduction and command output

### Build and replay

The initial build used a copy of the note and its relative sibling dependencies, all under the output directory. The machine had the pinned Lean version. The unmodified Lake configuration attempted a network clone.


```text
$ lean --version && lake --version && git -C "$src" rev-parse HEAD
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
a9d52cd52f439085d5bcb306a8c318cd258878e9
$ lake build
info: mathlib: cloning https://github.com/leanprover-community/mathlib4
info: stderr:
Cloning into '<audit_root>/megaswarm/000011-bitcoin-upgrade/results/build/000011-bitcoin-upgrade/lean/.lake/packages/mathlib'...
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
exit 1
```


I found 8,908 local cache archives tagged with the exact Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612` from `lean/lakefile.toml:5–8`. I extracted these with the pinned toolchain's `leantar`. The first offline probe failed to find Mathlib because Lake replaced the environment search path ([probe.log](probe.log)). I linked the compiled dependencies into the temporary Lake library directory. [offline.toml](offline.toml) maps the sibling source roots locally and retains the note's strict implicit-variable settings. No note Lean file was edited. The cache revision tags provide provenance, with the installed toolchain and cached libraries still trusted. The replay uses those dependencies as imports.

[reproduce.sh](reproduce.sh) collects the successful steps into a rerun in a fresh directory under this output root. Run `bash reproduce.sh` here with the same source tree, Lean installation and local archive cache. [prepare.sh](prepare.sh) uses the [pinned archive list](pinned.tsv). [run.sh](run.sh) invokes Lake. The original run used the constituent commands. The temporary build tree and extracted library copies can be regenerated. The evidence is in [build.log](build.log), [Axioms.log](Axioms.log), [modules.txt](modules.txt), [replay.log](replay.log) and [verification.log](verification.log).


```text
$ lake -f offline.toml build Upgrade +Test.Vectors
[final lines]
✔ [111/115] Built Witness.ManyKeys (9.5s)
✔ [112/115] Built Proof.ManyKeysQuantum (7.6s)
✔ [113/115] Built Solution (6.1s)
✔ [114/115] Built Witness.SmallKeys (15s)
Build completed successfully (115 jobs).
exit 0
$ lake -f offline.toml env lean --run "$AUDIT/Replay.lean" < "$AUDIT/modules.txt"
<audit_root>/megaswarm/000011-bitcoin-upgrade/results/Replay.lean:54:17: warning: `Lean.Environment.replay` has been deprecated: Use `Lean.Kernel.Environment.replay` instead

Note: The updated constant has a different type:
  Std.HashMap Name ConstantInfo → Kernel.Environment → IO Kernel.Environment
instead of
  Std.HashMap Name ConstantInfo → Environment → IO Environment

Note: The updated constant is in a different namespace. Dot notation may need to be changed (e.g., from `x.replay` to `Kernel.Environment.replay x`).
exit 0
$ python3 verify.py
Rebuilt 76 of 76 local modules and 37 dependency modules.
All rebuilt dependency sources match the sibling notes.
Zero exit codes: build, Axioms, replay, Short, RequestScope, CoverScope, CsvScope
Checked 231 axiom outputs against the requested names.
213 depends on axioms: [propext, Classical.choice, Quot.sound]
5 does not depend on any axioms
7 depends on axioms: [propext]
6 depends on axioms: [propext, Quot.sound]
Replay input matches all 76 local Lean modules exactly.
```


[Replay.lean](Replay.lean) is copied from `../../tools/lean/Replay.lean:1–55`. It loads external imports separately, then sends the local constants back through Lean's kernel. The deprecation warning refers to its API. Its external driver uses `unsafe` and `partial` for module loading and traversal. It is outside the 76 files and is never imported into the theorem statements. It exited successfully. This was a Lean kernel replay, with no independent second kernel in this run.

The note's historical `results/check-full.txt:47–66` reports a build, 156+10 verifier rows, eight signing rows, 111 modules audited and replayed, 230 locked statements, and con-leche and nanoda checks. Those counts use the repository's broader selection and different build targets. I used the locked names to select declarations, without recomputing the lock hashes or running the repository's fault controls. `check.sh:12–19,41–45,64–76` separates the build, tests, checks and mutation work.

### Trust scan and direct axiom results

[inventory.py](inventory.py) read the complete text of each file, including the generated vectors. [matches.tsv](matches.tsv) identifies all scan hits. These counts are source-token observations. The dependency checks below examine the compiled declarations.


```text
$ python3 inventory.py
76 files, 11912 lines. Copies byte-identical.
{'Challenge': 1, 'Proof': 46, 'Solution': 1, 'Spec': 13, 'Test': 1, 'Witness': 14}
#print axioms 0
#print 0
sorry 0
sorryAx 0
admit 0
axiom 0
opaque 0
native_decide 0
partial 0
unsafe 0
implemented_by 0
extern 0
run_tac 0
elab 0
macro 1
initialize 0
run_meta 0
ofReduceBool 0
ofReduceNat 0
exact? 0
decide +kernel 190
set_option 3
21 Challenge propositions, 22 Solution theorems, including dspr_row_quantum_of.
231 axiom checks requested, including 209 non-Challenge lock entries.
Wrote sources.tsv, declarations.tsv, matches.tsv, signatures.md and Axioms.lean
```


The only macro is a local tactic (`lean/Proof/Shrincs/Fips205.lean:85–91`) that expands to ordinary tactics. The only option changes disable the unused-section-variable linter (`lean/Proof/DsprClassical.lean:4`, `lean/Proof/DsprForms.lean:4`, `lean/Witness/Dspr.lean:6`). `decide +kernel` occurs in rational arithmetic and vectors, among other checks. No local declaration of an extra axiom or use of native decision was found. The historical audit's “1 statement opaque” at `results/check-full.txt:54` is accounted for by `lean/basis.txt:14`, which lists `String.Internal.append` for a library error message. The note lists its recursive functions and searches at `lean/basis.txt:1–13,23–30`.

[Axioms.lean](Axioms.lean) lines 17–37 check the proof terms directly against all corresponding propositions. Lines 38–268 request each solution theorem including the extra helper and all 209 non-Challenge entries of `lean/claims.lock:22–230`. The commands below show the full Solution portion. [Axioms.log](Axioms.log) contains all 231 outputs.


```text
$ bash check-lean.sh Axioms
'Upgrade.Solution.cover_notice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.cover_no_notice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.cover_replacement' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.cover_second_part' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.sharing_authorizes' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.sharing_malleability' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.many_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.many_keys_quantum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_eps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_many_keys' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_many_keys_quantum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_addresses' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_verifier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.shrincs_signer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_bit_form' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_row_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_keys_classical' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_row_quantum_of' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_quantum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_row_quantum' depends on axioms: [propext, Classical.choice, Quot.sound]
'Upgrade.Solution.dspr_keys_quantum' depends on axioms: [propext, Classical.choice, Quot.sound]
[209 additional results in Axioms.log]
exit 0
```


### Independent checks

All four supplemental modules use the copied project. [check-lean.sh](check-lean.sh) calls `lake -f offline.toml env lean` with both implicit-variable options disabled.


```text
$ bash check-lean.sh CoverScope
'Audit.before' depends on axioms: [propext, Quot.sound]
'Audit.scope' depends on axioms: [propext, Quot.sound]
exit 0
$ bash check-lean.sh RequestScope
'Audit.zeroCalls' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0
$ bash check-lean.sh CsvScope
([171], [171])
'Audit.ignoresOddNibble' depends on axioms: [propext, Classical.choice, Quot.sound]
exit 0
$ bash check-lean.sh Short
'Audit.outline_short' depends on axioms: [propext, Quot.sound]
exit 0
```


The sharing vectors in `lean/Witness/Vectors.lean:9–56` compute with a lookup table that returns zero for missing inputs (`lean/Witness/Reading.lean:102–103`). The producer documents this at `lean/tools/vectors.py:1–19`. I independently decoded every table entry using little-endian integers and checked each pair using Python's SHA-256. This checks the supplied values. It cannot establish that the model makes all the calls Bitcoin would make. The separate SHA-256 integration harness at `lean/Test/Vectors.lean:12–35,89–102` typechecked. I did not run its full signing or verification workload.


```text
$ python3 tables.py
[final line]
Verified 116 literal SHA-256 input/output pairs across 16 tables, 35 distinct inputs.
$ python3 csvcheck.py
scripts/vectors/verify.csv 156 rows, all consumed fields well formed.
scripts/vectors/verify_long.csv 10 rows, all consumed fields well formed.
lean/Test/sign.csv 8 rows, all consumed fields well formed.
6 distinct public keys
```

See [tables.py](tables.py), [tables.log](tables.log), [csvcheck.py](csvcheck.py) and [csvcheck.log](csvcheck.log).

## Exact declarations and hypotheses

All declarations below come from the source tree at `<repo>/notes/000011-bitcoin-upgrade`. Each theorem is in `Upgrade.Solution`. Its proposition is in `Upgrade.Challenge`. The helper takes the quantum theorem as an explicit input. The final row theorem supplies that proof.

### `Upgrade.Solution.cover_notice`

`lean/Solution.lean:17`

```lean
theorem cover_notice : Challenge.cover_notice := fun _ _ _ _ _ C O G => Cover.notice C O G
```

`lean/Challenge.lean:22–24`

```lean
def cover_notice : Prop :=
  ∀ (P : Protocol) (x Δ a : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ Δ →
    a ≤ d.c → a + Δ ≤ d.c + 1 → ¬ d.replace → Alone P (¬ P.pqc ·) → d.Shields a → Safe P x d Δ a
```

### `Upgrade.Solution.cover_no_notice`

`lean/Solution.lean:18`

```lean
theorem cover_no_notice : Challenge.cover_no_notice := fun _ _ _ _ _ C O G => Cover.no_notice C O G
```

`lean/Challenge.lean:27–29`

```lean
def cover_no_notice : Prop :=
  ∀ (P : Protocol) (x Δ D : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ D →
    2 * Δ ≤ D + 1 → d.lag = 0 → ¬ d.replace → Safe P x d Δ d.c
```

### `Upgrade.Solution.cover_replacement`

`lean/Solution.lean:19`

```lean
theorem cover_replacement : Challenge.cover_replacement := fun _ _ _ _ _ _ _ C O G => Cover.replacement C O G
```

`lean/Challenge.lean:33–35`

```lean
def cover_replacement : Prop :=
  ∀ (P : Protocol) (x Δ a n k : ℕ) (d : Disabling), Covered P → Ordered P → Guarantees P x Δ (Δ + k) →
    d.c = a + n → Δ ≤ n + k + 1 → d.replace → Alone P P.pqc → d.Shields a → Safe P x d Δ a
```

### `Upgrade.Solution.cover_second_part`

`lean/Solution.lean:20`

```lean
theorem cover_second_part : Challenge.cover_second_part := fun _ _ => Cover.harmless
```

`lean/Challenge.lean:38–40`

```lean
def cover_second_part : Prop :=
  ∀ (P : Protocol) (r : Run P), Able P → r.Legal → Discreet P r →
    ∃ r' : Run P, r'.Legal ∧ r'.Unswitched ∧ r'.outline = r.outline
```

### `Upgrade.Solution.sharing_authorizes`

`lean/Solution.lean:25–26`

```lean
theorem sharing_authorizes : Challenge.sharing_authorizes := fun _ _ _ _ W A =>
  ⟨Sharing.authorizes W A, fun w _ h => ⟨Sharing.signer_cost _ w h _, Sharing.signer_cost _ w h _⟩⟩
```

`lean/Challenge.lean:52–57`

```lean
def sharing_authorizes : Prop :=
  ∀ (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop) (Q : Type) (R : Q → Type) (W : World Q R) (A : Attacker Q R),
    unauthorized W (fun K r => r.message sha K) (Check.Passes sha verify) A ≤
      forgery verify W (forger sha A) + collides sha W (finder sha A) ∧
    ∀ (w : Q ⊕ Key → ℕ) (n : ℕ), A.Cost (fun c => w (c.map id (·.1))) n →
      (forger sha A).Cost (fun c => w (c.map id (·.1))) n ∧ (finder sha A).Cost (fun c => w (c.map id (·.1))) n
```

### `Upgrade.Solution.sharing_malleability`

`lean/Solution.lean:27–28`

```lean
theorem sharing_malleability : Challenge.sharing_malleability := fun _ _ _ _ _ _ _ _ _ a b c d e =>
  Sharing.rigid ⟨a, b, c, d, e⟩
```

`lean/Challenge.lean:61–67`

```lean
def sharing_malleability : Prop :=
  ∀ (sha : Bytes → Digest) (verify : Key → Digest → Bytes → Prop) (E : Curve) (sites : List (Site E)) (tx tx' : Tx)
    (read read' : Site E → Reading) (I : Issued E),
    Signed sha verify sites tx read I → Once I → Used sites tx read I → Single sites tx read →
    Separated sha sites tx read I → Variant sites tx tx' → (∀ s ∈ sites, s.Passes sha verify tx' (read' s)) →
    tx' = tx ∨ (∃ s ∈ sites, ¬ s.Genuine sha I (read' s)) ∨
      ∃ x y, collision sha (allHashed sha sites read read' I) = some (x, y) ∧ x ≠ y ∧ sha x = sha y
```

### `Upgrade.Solution.many_keys`

`lean/Solution.lean:33`

```lean
theorem many_keys : Challenge.many_keys := fun _ _ _ _ _ _ _ A q h hc => ManyKeys.many_keys A q h hc
```

`lean/Challenge.lean:76–82`

```lean
def many_keys : Prop :=
  ∀ (V U : Type) [Fintype V] [Inhabited V] [Finite U] (K : U → ManyKeys.Key V) [∀ u, Nonempty (K u).Draw]
    (A : ManyKeys.Attacker K) (q : ℕ),
    (∀ u, Fintype.card V ≤ Fintype.card (K u).RF ∧ Fintype.card V ≤ Fintype.card (K u).DF) →
    (ManyKeys.play A).Cost ManyKeys.cost q →
    Pr (ManyKeys.game A) ManyKeys.Wins ≤
      q * (ManyKeys.sigma K + ManyKeys.eps K) + Pr (ManyKeys.game A) ManyKeys.Abandons
```

### `Upgrade.Solution.many_keys_quantum`

`lean/Solution.lean:35–36`

```lean
theorem many_keys_quantum : Challenge.many_keys_quantum :=
  fun _ _ _ _ _ _ _ _ A q h hc => ManyKeys.many_keys_quantum A q h hc
```

`lean/Challenge.lean:85–93`

```lean
def many_keys_quantum : Prop :=
  ∀ (V U : Type) [Fintype V] [Inhabited V] [Finite U] (K : U → ManyKeys.Key V) [∀ u, Nonempty (K u).Draw]
    (G : Quantum.Reg (ManyKeys.Input K)) (A : ManyKeys.QProg K G (ManyKeys.Forgery K)) (q : ℕ),
    (∀ u, Fintype.card V ≤ Fintype.card (K u).RL ∧ Fintype.card V ≤ Fintype.card (K u).RF ∧
      Fintype.card V ≤ Fintype.card (K u).DF) →
    (ManyKeys.qplay A).Cost (Quantum.weight 1 ManyKeys.cost) q →
    Pr (ManyKeys.game A.den) ManyKeys.Wins ≤
      4 * q ^ 2 * (ManyKeys.sigma K ^ (1 / 2 : ℝ) + (Fintype.card V : ENNReal)⁻¹ ^ (1 / 2 : ℝ) +
        ManyKeys.eps K ^ (1 / 2 : ℝ)) ^ 2 + Pr (ManyKeys.game A.den) ManyKeys.Abandons
```

### `Upgrade.Solution.shrincs_eps`

`lean/Solution.lean:38`

```lean
theorem shrincs_eps : Challenge.shrincs_eps := fun _ _ _ tree => ⟨Shrincs.eps_ge tree, Shrincs.eps_le' tree⟩
```

`lean/Challenge.lean:97–100`

```lean
def shrincs_eps : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place),
    2⁻¹ ^ 127 ≤ ManyKeys.eps (fun u => Shrincs.shrincs n (tree u)) ∧
    ManyKeys.eps (fun u => Shrincs.shrincs n (tree u)) ≤ 2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161
```

### `Upgrade.Solution.shrincs_many_keys`

`lean/Solution.lean:40–41`

```lean
theorem shrincs_many_keys : Challenge.shrincs_many_keys :=
  fun _ _ _ tree A q c => Shrincs.shrincs_bound tree A q fun k => many_keys _ _ _ A q k c
```

`lean/Challenge.lean:103–106`

```lean
def shrincs_many_keys : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place)
    (A : ManyKeys.Attacker fun u => Shrincs.shrincs n (tree u)) (q : ℕ), (ManyKeys.play A).Cost ManyKeys.cost q →
    Pr (ManyKeys.game A) ManyKeys.Wins ≤ q * (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161)
```

### `Upgrade.Solution.shrincs_many_keys_quantum`

`lean/Solution.lean:42–43`

```lean
theorem shrincs_many_keys_quantum : Challenge.shrincs_many_keys_quantum :=
  fun _ _ _ tree G A q c => Shrincs.shrincs_bound_quantum tree A.den q fun k => many_keys_quantum _ _ _ G A q k c
```

`lean/Challenge.lean:109–115`

```lean
def shrincs_many_keys_quantum : Prop :=
  ∀ (n : ℕ) (U : Type) [Finite U] (tree : U → Fin 256 → Fin (2 ^ 64) → Shrincs.Place)
    (G : Quantum.Reg (ManyKeys.Input fun u => Shrincs.shrincs n (tree u)))
    (A : ManyKeys.QProg _ G (ManyKeys.Forgery fun u => Shrincs.shrincs n (tree u))) (q : ℕ),
    (ManyKeys.qplay A).Cost (Quantum.weight 1 ManyKeys.cost) q →
    Pr (ManyKeys.game A.den) ManyKeys.Wins ≤
      4 * q ^ 2 * (2⁻¹ ^ 64 + (2⁻¹ ^ 127 + Nat.card U * 2⁻¹ ^ 161) ^ (1 / 2 : ℝ)) ^ 2
```

### `Upgrade.Solution.shrincs_addresses`

`lean/Solution.lean:45`

```lean
theorem shrincs_addresses : Challenge.shrincs_addresses := Shrincs.address_injective
```

`lean/Challenge.lean:121`

```lean
def shrincs_addresses : Prop := Function.Injective Tw.address
```

### `Upgrade.Solution.shrincs_verifier`

`lean/Solution.lean:48–50`

```lean
theorem shrincs_verifier : Challenge.shrincs_verifier := fun _ _ H pk m =>
  ⟨fun b => by simp only [accepts_iff]; exact verify_iff H pk m b,
   fun _ _ h h' => encode_unique H ((accepts_iff ..).1 h) ((accepts_iff ..).1 h')⟩
```

`lean/Challenge.lean:125–129`

```lean
def shrincs_verifier : Prop :=
  ∀ (n tries : ℕ) (H : ∀ i : (scheme n tries).In, (scheme n tries).Out i) (pk : Word × Word) (m : Msg n),
    (∀ b, shrincsVerify H m b pk = true ↔ ∃ σ, encode σ = b ∧ (Scheme.verify pk m σ).eval H = PMF.pure true) ∧
    ∀ σ σ', (Scheme.verify pk m σ).eval H = PMF.pure true → (Scheme.verify pk m σ').eval H = PMF.pure true →
      encode σ = encode σ' → σ = σ'
```

### `Upgrade.Solution.shrincs_signer`

`lean/Solution.lean:53–54`

```lean
theorem shrincs_signer : Challenge.shrincs_signer := fun _ _ w s m =>
  ⟨roots_eq w, answer_signL w s m, fun p a b => (congrArg _ (ite_eq_left ⟨a, b⟩)).trans (signF_eq w p m)⟩
```

`lean/Challenge.lean:132–138`

```lean
def shrincs_signer : Prop :=
  ∀ (n : ℕ) (tree : Fin 256 → Fin (2 ^ 64) → Place) (w : (shrincs n tree).World) (s : (shrincs n tree).Past) (m : Msg n),
    Key.answer w s .pub = shrincsKeygen w.H (w.seed .skSeed) (w.seed .skPrf) tree ∧
    (Key.count s < 2 ^ 40 → (Key.answer w s (.signL m)).1.map encode =
      some (signStateless w.H (w.seed .skSeed) (w.seed .skPrf) tree m)) ∧
    ∀ p, (shrincs n tree).Live (.inr p) → ¬ Key.Used s p → (Key.answer w s (.signF p m)).map encode =
      signStateful w.H (w.seed .skSeed) (w.seed .skPrf) tree p m
```

### `Upgrade.Solution.dspr_classical`

`lean/Solution.lean:58`

```lean
theorem dspr_classical : Challenge.dspr_classical := fun _ _ _ _ _ _ _ _ _ _ D A q => Dspr.classical D A q
```

`lean/Challenge.lean:148–152`

```lean
def dspr_classical : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (A : Attacker S T M Y) (q : ℕ),
    card Y ≤ D.card → A.Cost cost q →
    right D A - wrong D A ≤ (q + 1) / card Y ∧ ((q + 1 : ℝ) ≤ 0.3 * card Y → right D A ≤ wrong D A)
```

### `Upgrade.Solution.dspr_bit_form`

`lean/Solution.lean:59`

```lean
theorem dspr_bit_form : Challenge.dspr_bit_form := fun _ _ _ _ _ _ _ _ _ _ D B => Dspr.advantage_eq D B
```

`lean/Challenge.lean:162–165`

```lean
def dspr_bit_form : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (B : Namer S T M Y),
    advantage D B = max 0 (right D B.claims - wrong D B.claims)
```

### `Upgrade.Solution.dspr_row_classical`

`lean/Solution.lean:60`

```lean
theorem dspr_row_classical : Challenge.dspr_row_classical := fun _ _ _ _ _ _ _ _ _ _ D B q => Dspr.row_classical D B q
```

`lean/Challenge.lean:168–171`

```lean
def dspr_row_classical : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (B : Namer S T M Y) (q : ℕ),
    card Y ≤ D.card → B.Cost cost q → advantage D B ≤ (2 * q + 1) / card Y
```

### `Upgrade.Solution.dspr_keys_classical`

`lean/Solution.lean:61`

```lean
theorem dspr_keys_classical : Challenge.dspr_keys_classical := fun _ _ _ _ _ _ _ _ A q => Dspr.Keys.classical A q
```

`lean/Challenge.lean:181–184`

```lean
def dspr_keys_classical : Prop :=
  ∀ (K M Y : Type) [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y] (A : Keys.Attacker K M Y) (q : ℕ),
    card Y ≤ card M → A.Cost Keys.cost q →
    Keys.right A - Keys.wrong A ≤ (q + 1) / card Y ∧ ((q + 1 : ℝ) ≤ 0.3 * card Y → Keys.right A ≤ Keys.wrong A)
```

### `Upgrade.Solution.dspr_row_quantum_of`

`lean/Solution.lean:62–63`

```lean
theorem dspr_row_quantum_of (h : Challenge.dspr_quantum) : Challenge.dspr_row_quantum :=
  fun S T M Y _ _ _ _ _ _ D G B q hS hD c => Dspr.row_quantum D B q c fun A n => h S T M Y D G A q n hS hD
```

### `Upgrade.Solution.dspr_quantum`

`lean/Solution.lean:68–69`

```lean
theorem dspr_quantum : Challenge.dspr_quantum :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN hS hD hA => Dspr.Q.quantum hA hN hS hD
```

`lean/Challenge.lean:155–159`

```lean
def dspr_quantum : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (G : Quantum.Reg (S × T × M)) (A : QAttacker S T M Y G) (q : ℕ),
    32 ≤ card Y → card Y ≤ card S → card Y ≤ D.card → A.Cost (Quantum.weight 1 cost) q →
    right D A.den - wrong D A.den ≤ 32 * q ^ 2 / card Y
```

### `Upgrade.Solution.dspr_row_quantum`

`lean/Solution.lean:70`

```lean
theorem dspr_row_quantum : Challenge.dspr_row_quantum := dspr_row_quantum_of dspr_quantum
```

`lean/Challenge.lean:174–178`

```lean
def dspr_row_quantum : Prop :=
  ∀ (S T M Y : Type) [Fintype S] [Fintype T] [Fintype M] [Fintype Y] [Nonempty S] [Nonempty Y]
    (D : Finset M) (G : Quantum.Reg (S × T × M)) (B : QNamer S T M Y G) (q : ℕ),
    card Y ≤ card S → card Y ≤ D.card → B.Cost (Quantum.weight 1 cost) q →
    advantage D B.den ≤ 32 * (q + 1) ^ 2 / card Y
```

### `Upgrade.Solution.dspr_keys_quantum`

`lean/Solution.lean:71–72`

```lean
theorem dspr_keys_quantum : Challenge.dspr_keys_quantum :=
  fun _ _ _ _ _ _ _ _ _ _ _ hN hM hA => Dspr.Keys.Q.quantum hA hN hM
```

`lean/Challenge.lean:187–191`

```lean
def dspr_keys_quantum : Prop :=
  ∀ (K M Y : Type) [Fintype K] [Fintype M] [Fintype Y] [Nonempty M] [Nonempty Y]
    (G : Quantum.Reg (K × M)) (A : Keys.QAttacker K M Y G) (q : ℕ),
    32 ≤ card Y → card Y ≤ card M → A.Cost (Quantum.weight 1 Keys.cost) q →
    Keys.right A.den - Keys.wrong A.den ≤ 16 * q ^ 2 / card Y
```
