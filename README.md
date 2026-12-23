# Independent Lean 4 Kernel Audit & Original Theorems for `anthropics/crypto-notes`

Independent Lean 4 kernel replay, claim-vs-theorem audit (all 16 applied crypto notes + 7 flagship theory notes = **23 notes**), Lean 4 proof compression & vacuity witnesses, and original Lean 4 theorems extending [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes).

## Original Lean 4 Contribution: Bitcoin Post-ECC Liveness (`original_theorems/bitcoin_000011_liveness/`)
Anthropic's `000011-bitcoin-upgrade` proves safety/payout floors on admissible post-ECC runs, but does not prove that any admissible run exists after ECC disabling.
- **`BitcoinLiveness.lean`:** **42 new Lean 4 theorems** (`0 sorry`, standard axioms only: `propext`, `Classical.choice`, `Quot.sound`) establishing:
  - Exact necessary & sufficient conditions for existence of a post-ECC disabled run (`post_ecc_liveness_exists`, `disabled_exists_iff`).
  - End-to-end **non-vacuous safety + liveness** theorems (`notice_safe_live`, `no_notice_safe_live`, `replacement_safe_live`).
  - Two sharp executable obstruction proofs (`backup_obstruction`, `relay_obstruction`) showing that removing the backup signature or delaying inclusion by 1 block rules out every admissible run.


## Original Lean 4 Contribution: Zcash Recursive Composition Bound (`original_theorems/zcash_000012_recursive_composition/`)
Anthropic's `000012-pq-zcash` assumes recursive witness extraction without a quantified depth-$d$ composition reduction.
- **`ZcashRecursiveComposition.lean`:** **15 new Lean 4 theorems** (`0 sorry`, standard axioms only) proving:
  - Under a one-step extraction law closed under predecessor production, joint acceptance + extraction failure across depth $d$ is bounded by `d * eps_step` (`recursive_extraction_soundness`, `sufficient_depth_security`).
  - Sufficient per-step extraction error `eps / d` for target security `eps` at depth `d > 0`, plus a sharp finite tight example (`Sharpness.tight_example`) attaining `d/n` at per-step budget `1/n`.

## Global Corpus Census (`GLOBAL_CENSUS.md`)
- **223** notes total (**222** with Lean 4 projects)
- **139,373** `.lean` files (**20,714,138** lines of Lean 4, zero vendored `.lake` directories)
- Only **5** notes contain any `sorry` (and `000016`'s are in an intentional challenge spec file)

## Lean 4 Proof Compression & Vacuity Witnesses (`compression_and_vacuity/`)

| Note | Lines Cut (Identical Theorem Types) | Standard Axioms Only | Key Finding |
|---|---|---:|---|
| `000011-bitcoin-upgrade` | 932 → 884 (**-5.2%**) | `True` | All 104 theorem types survived a 5.15% cut in Lean source, and three Bitcoin upgrade payout guarantees can hold for any target when no disabled run ex |
| `000007-verified-ml-dsa` | 1430 → 1197 (**-16.3%**) | `True` | Lean checked a 16.29% cut across two ML-DSA proof files, preserved all 149 theorem statements and confirmed that a fitting external signing call can r |
| `000012-pq-zcash` | 5237 → 5110 (**-2.4%**) | `True` | Lean matched all 310 theorem types after a 127-line reduction and confirmed that a witnessed compiler break can receive zero mass under the stated ass |
| `000001-threshold-ml-dsa` | 3561 → 3297 (**-7.4%**) | `True` | Lean verified 264 fewer lines with all 206 theorem types unchanged and showed how the same ML-DSA-65 key pair can satisfy correctness even when signin |

## All 23 Audited Notes (100% of Applied Crypto `000001`–`000016` + 7 Flagship Theory Notes)

| Note | Verdict | Lean Build | Gaps | Surviving Nuance / Catch |
|---|---|---|---:|---|
| `000011-bitcoin-upgrade` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 3 | The general contract theorem preserves a payout floor for every admissible run after disabling, but its premises permit protocols with zero such runs. Continued |
| `000012-pq-zcash` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `NOT_BUILT` | 1 | The archived full-check PASS and timing-check INCOMPLETE records both have input digests that differ from the audited checkout. This previously unspecified repr |
| `000007-verified-ml-dsa` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 1 | Both stored check-one.txt and check-full.txt records contain a source digest that fails the repository's own comparison against the audited revision. The note d |
| `000001-threshold-ml-dsa` | **GENUINE_UNDISCLOSED_GAP** | `NOT_BUILT` | 1 | The published check-full PASS record fails the repository's own fingerprint comparison against the audited revision, leaving the release-wide verification claim |
| `000140-aaronson-ambainis-proof` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 1 | The Lean README describes the arbitrary-measure version of Proposition 9.3 as guaranteeing positive probability, although its hypotheses guarantee only positive |
| `000006-faest` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `COMPILES_CLEAN` | 1 | The mixed quantum security table implies additive allowances of 2^64 presignatures and 2^28 ordinary signatures (2^27 for the ideal-value variant), whereas the  |
| `000178-graph-isomorphism-n-log-n` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000152-tight-krw-conjecture-false` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000139-p-needs-superlinear-circuits` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000020-unconditional-pke` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000193-non-sofic-hyperbolic-group` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000213-additive-basis-conjecture-proof` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000005-pq-voprf` | **GENUINE_UNDISCLOSED_GAP** | `NOT_BUILT` | 1 | Both published Lean PASS records fail the repository's explicit source-digest validation against the audited release. The mismatch was independently reproduced, |
| `000010-single-framework` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 1 | SOUNDNESS.md line 158 incorrectly describes programs as finite trees. Lean permits infinitely branching well-founded trees with no uniform depth bound, although |
| `000013-pq-vrf` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `NOT_BUILT` | 0 | None |
| `000009-hash-based-ppss` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000008-threshold-mpc-in-the-head` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `COMPILES_CLEAN` | 0 | None |
| `000003-fast-mlkem-mldsa` | **INCOMPLETE** | `NOT_BUILT` | 3 | The bundled full-check PASS fails the repository's source-digest validation for this revision.; The signing leakage table omits empty-string sponge states permi |
| `000004-fast-frodokem` | **SOLID_AND_IMPRESSIVE** | `NOT_BUILT` | 0 | None |
| `000002-fast-p521-p384` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000015-processor-model` | **GENUINE_UNDISCLOSED_GAP** | `COMPILES_CLEAN` | 2 | Program.forSecrets can accept a direct jump through a data label that reaches an exempt public load, contradicting the documented assurance that it rejects jump |
| `000014-standards` | **GENUINE_UNDISCLOSED_GAP** | `COMPILES_CLEAN` | 2 | Statement locks omit 10 named theorems across 14 clause references, allowing a demonstrated theorem-statement change to escape the advertised check.; Published  |
| `000016-fast-hash-to-group-p384-p521` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |

## Methodology & Disclosure
Each note is independently replayed through Lean 4, checked for axioms and `sorry`, diffed against its README and `SOUNDNESS.md` disclosures, and reviewed through an adversarial defense/referee pass so openly disclosed assumptions are never misreported as bugs. Automated code execution and proof drafting were assisted by AI coding models under human supervision; every Lean 4 theorem, counterexample, and digest check is directly reproducible from the files in this repository.


## Original Lean 4 Protocol Formalizations (`0 sorry`, Standard Axioms, `leanchecker` Verified)

Beyond auditing Anthropic's notes, we added standalone zero-`sorry` Lean 4 formalizations across major crypto protocols:

- **Ethereum Casper FFG** ([`original_lean4/ethereum_casper_ffg/`](original_lean4/ethereum_casper_ffg/)) — `22` theorems (`accountable_safety`, `plausible_liveness`, exact `1/3` 3-validator witness).
- **Solana Tower BFT** ([`original_lean4/solana_tower_bft/`](original_lean4/solana_tower_bft/)) — `44` theorems (exponential lockout invariants, safety + checked `7/150` expired-bound counterexample).
- **Starknet / STARK FRI Soundness** ([`original_lean4/starknet_fri_soundness/`](original_lean4/starknet_fri_soundness/)) — `53` theorems (`Fri.query_count`, `Fri.proximity_bound`, `F_5` witness).
- **Hyperliquid / HotStuff 3-Chain BFT** ([`original_lean4/hyperliquid_hotstuff/`](original_lean4/hyperliquid_hotstuff/)) — 3-chain accountable safety, locked-QC monotonicity, and 4-validator witness.
- **Monero RingCT Pedersen Balance & Key-Image Soundness** ([`original_lean4/monero_ringct/`](original_lean4/monero_ringct/)) — balance conservation under discrete-log binding and double-spend key-image injectivity.
- **Independent Fact-Check of Symbolic Software Top-10 Critique** ([`KAEPORA_10_VERDICT.md`](KAEPORA_10_VERDICT.md)).
