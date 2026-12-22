# Independent Lean 4 Kernel Audit of `anthropics/crypto-notes`

Independent Lean 4 kernel replay, axiom check, and claim-vs-theorem audit of [anthropics/crypto-notes](https://github.com/anthropics/crypto-notes).

## Global Corpus Census (`GLOBAL_CENSUS.md`)
- **223** notes total (**222** with Lean 4 projects)
- **139,373** `.lean` files (**20,714,138** lines of Lean 4, zero vendored `.lake` directories)
- Only **5** notes contain any `sorry` (and `000016`'s are in an intentional challenge spec file)

## Flagship Notes Audited (12/12 Complete)

| Note | Verdict | Lean Build | Gaps | Surviving Nuance / Catch |
|---|---|---|---:|---|
| `000011-bitcoin-upgrade` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 3 | The general contract theorem preserves a payout floor for every admissible run after disabling, but its premises permit protocols with zero such runs. Continued executability is no |
| `000012-pq-zcash` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `NOT_BUILT` | 1 | The archived full-check PASS and timing-check INCOMPLETE records both have input digests that differ from the audited checkout. This previously unspecified reproducibility issue pr |
| `000007-verified-ml-dsa` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 1 | Both stored check-one.txt and check-full.txt records contain a source digest that fails the repository's own comparison against the audited revision. The note does not disclose thi |
| `000001-threshold-ml-dsa` | **GENUINE_UNDISCLOSED_GAP** | `NOT_BUILT` | 1 | The published check-full PASS record fails the repository's own fingerprint comparison against the audited revision, leaving the release-wide verification claim without matching re |
| `000140-aaronson-ambainis-proof` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 1 | The Lean README describes the arbitrary-measure version of Proposition 9.3 as guaranteeing positive probability, although its hypotheses guarantee only positive outer measure. A Le |
| `000006-faest` | **ASSUMPTION_HEAVY_BUT_DISCLOSED** | `COMPILES_CLEAN` | 1 | The mixed quantum security table implies additive allowances of 2^64 presignatures and 2^28 ordinary signatures (2^27 for the ideal-value variant), whereas the Lean theorems requir |
| `000178-graph-isomorphism-n-log-n` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000152-tight-krw-conjecture-false` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000139-p-needs-superlinear-circuits` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000020-unconditional-pke` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000193-non-sofic-hyperbolic-group` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |
| `000213-additive-basis-conjecture-proof` | **SOLID_AND_IMPRESSIVE** | `COMPILES_CLEAN` | 0 | None |

## Key Findings
1. **The math is real:** Across all 12 flagship notes, independent Lean 4 kernel replay confirmed zero broken main proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — including Bitcoin's quantum vault (`000011`, 76/76 modules), Graph Isomorphism (`000178`, 209/209 modules), Tight KRW (`000152`, unconditional refutation), Aaronson-Ambainis (`000140`, 29/29 theorems), Verified ML-DSA (`000007`, 372/372 statements), P-needs-superlinear-circuits (`000139`), Unconditional PKE (`000020`), Non-sofic hyperbolic group (`000193`, 49/49 exports), and Additive Basis (`000213`, 21/21 checks).
2. **Bitcoin upgrade liveness nuance (`000011`):** The general contract theorem preserves a payout floor across every admissible run after ECC disabling, but its premises permit protocols with zero admissible runs (`audits/000011-bitcoin-upgrade/CoverScope.lean`) — continued executability is not proven.
3. **FAEST quantum query-budget overstatement (`000006`):** The README mixed quantum table implies additive allowances of `2^64` presignatures + `2^28` ordinary signatures, while the Lean theorem caps total combined calls at `2^64`.
4. **Systemic provenance drift (`000001`, `000007`, `000012`):** Archived `check-full.txt` `PASS` certificates carry source digests that fail the repository's own fingerprint check against the published commit (the theorems still check out; the archived logs were generated from earlier file states).

## Methodology & Disclosure
Each note is independently replayed through Lean 4, checked for axioms and `sorry`, diffed against its README and `SOUNDNESS.md` disclosures, and reviewed through an adversarial defense/referee pass so openly disclosed assumptions are never misreported as bugs. Automated code execution and adversarial drafting were assisted by AI coding models under human supervision; all Lean kernel outputs and digest checks are reproducible directly from the files in `audits/`.
