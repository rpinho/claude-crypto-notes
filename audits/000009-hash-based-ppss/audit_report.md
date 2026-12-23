# Lean 4 claim-vs-proven audit · 000009-hash-based-ppss

**Source** `<repo>/notes/000009-hash-based-ppss`  
**Evidence directory** `<audit_root>/megaswarm_wave2_applied/000009-hash-based-ppss/results/`

Note references use the source root above. To keep the tables short, a bare Lean filename such as `Game.lean` means `lean/OneRound/Game.lean`. Line numbers are one-based. Links to logs and audit files are relative to the evidence directory. The note's own `results/` is always identified as source evidence.

## Verdict

**All 68 Lean modules typechecked. All 242 registered statement hashes matched, and Lean's kernel replay accepted all 68 modules.** The ten main theorem proofs and ten corresponding solution wrappers depend only on `propext`, `Classical.choice` and `Quot.sound`. The concrete Theorems 1, 3 and 5 are supported for their stated games. The formal oracle instantiation of Corollary 6 uses a different resource bound from the paper. I found no proof hole or globally impossible premise in the main exports.

The central distinction is between a **finite game inequality** and a **security guarantee for deployed PPSS**. The formal results give the former, including concrete constants. A random oracle, ideal channel behavior, uniform sampling, fixed corruption set, typing rules and state transitions determine what those inequalities mean. The paper separately argues the asymptotic threshold and the connection to actual channels. There is no verified translation from the Lean schemes to the Python programs. The note is explicit about these boundaries in `SOUNDNESS.md:3–7,78–95,148–158,213`.

**One confirmed documentation error** concerns mutation accounting. **One impossible combination** occurs inside a parameterized test theorem. Neither changes any central proof. See the findings below. This audit verifies existing mathematical statements and their supporting evidence. It does not evaluate cryptographic hardness or develop attacks against the scheme.

## 1. What the exports establish

The name in each row has prefix `OneRound.`. The statement is the corresponding `OneRound.Claim.*` definition in `lean/Challenge.lean`. A theorem with prefix `OneRound.Solution.` inhabits exactly that proposition in `lean/Solution.lean:6–28`. For instance, line 24 is `theorem Sharing.secure : Claim.Sharing.secure := @OneRound.Sharing.secure`. The solutions are short because they reference proved theorems. The claim definitions alone supply no proof. Appendix A includes the exact claim definitions with every source binder. [Lean output](axioms.log) includes the elaborated types, including section variables and type class hypotheses.

| Export | Claim lines | Solution line | Direct theorem and proof | Scope |
|---|---:|---:|---|---|
| `lower_bound` | 12–19 | 8 | `LowerBound.lean:41–56` | Theorem 3(a), restricted game |
| `lower_bound_recoveries` | 22–29 | 10 | `LowerBound.lean:59–76` | Theorem 3(b), restricted game |
| `Tickets.correct` | 36–43 | 12 | `Secure.lean:22–30` | undisturbed recovery |
| `Tickets.secure` | 46–55 | 14 | `Secure.lean:32–39` | Theorem 1, distinguishing |
| `Tickets.secure_hashed` | 58–67 | 16 | `Secure.lean:42–49` | oracle instantiation |
| `Tickets.right_key` | 70–76 | 18 | `Secure.lean:64–68` | Theorem 1, false key |
| `Sharing.correct` | 84–90 | 20 | `Secure.lean:88–94` | Theorem 5(a) |
| `Sharing.right_key` | 93–99 | 22 | `Secure.lean:96–101` | Theorem 5(b) |
| `Sharing.secure` | 102–113 | 24 | `Secure.lean:104–112` | Theorem 5(c) |
| `Sharing.secure_hashed` | 117–130 | 26 | `SecureHashed.lean:11–48` | move-bounded Corollary 6 |

Throughout, write `d = |D|`, `v = |V|`, `f = #M`, `N = |Server|` in the full game and `G = floor(qS/(T−f))/d`. The inner division is natural-number division. The remaining bounds are real. The key space `K` in Theorem 3 is generic. In the protocols, the recovered key and check value have type `V`, while `Key` is the PRF key type.

### Restricted game and lower bound

* **Theorem 3** (`README.md:7,23–31,39,131`, `SOUNDNESS.md:29–30`, `writeup/lowerbound.tex:45–51`). The server type represents the fixed set of size T. For finite oracle domain and finite nonempty answer types, finite servers, dictionary and nonempty key space, the premises are `P.Queries q`, `1 ≤ q`, `f₀ < T ≤ 2 f₀`, and `∀ pw, π ≤ Pr (P.Recovers pw)`. For d ≥ 2, there exist M of size at most f₀ and an adversary with at most `2^28 q³` queries whose advantage is at least `(1+1/32)/d − (1−π) − 2/|K|`. For d ≥ 3 the numerator becomes `A.recoveries+1+1/32`. These are separate existential conclusions. There is no efficiency premise or time conclusion.
* **Lemma 2 and probability machinery** (`SOUNDNESS.md:31–32,84,173–175`, `README.md:33–35,137–144`). `Pr_eq_uniformOn` relates the finite average to Mathlib with measurable singletons (`Prob.lean:33–41`). `Scene.Pr_not_done` needs a positive threshold and budget, agreement and a bound on queried points. It gives `q/(θ n)`. `Scene.Pr_meets` needs a nonnegative threshold, agreement and at most k new points selected from the history. It bounds the **joint event** of completion and meeting by `kθ` (`Learner.lean:166–185`). `expect_redraw` requires `Stopping` (`Oracle.lean:181–202`). `Split.g_nonneg`, `g_le_one`, `g_of_not_done`, `learner_queries` are in `Split.lean:109–124`. `Split.honest` and `Split.attack` have errors `5/e` and `3/e` (`Honest.lean:92–95`, `Attack.lean:152–154`). `OneRound.Witness.lemma_two` states the combined result for a protocol and split with `P.Queries q`, `q,e ≥ 1`, and two password arguments. Its budgets are `n = 4q³e⁴+5q²e²` and `n+2q` (`lean/Witness/Lemmas.lean:24–39`, `writeup/lowerbound.tex:19–25`). The split and constants are assembled in `LowerBound.lean:10–39`.
* **Full-game transfer** (`README.md:133`, `SOUNDNESS.md:33–35,86–87`). `Scheme.oneRound` takes the first step, initial server state and second-step output for a supplied set and encoding. `Scheme.plainGame` uses `Fin qU` clients, one correct typing map and a uniform public oracle (`LowerBoundFull.lean:13–35`). `Protocol.Adversary.advantage_full` requires a query bound, public access to all points and `qU = 0 → A.recoveries = 0` (lines 97–118,173–192). `lower_bound_full` uses the query and recovery hypotheses **on that projection**, with `S : Sets Server T` and `word : D ↪ W`. It bounds the total request and query list lengths by `T−#M` and `2^28 q³`, with `qU ≤ 1` and the extra numerator term only for d ≥ 3 (lines 197–214). This does not transfer arbitrary multi-round correctness. The mapping to the paper's more general game remains an argument by reading.
* **Boundary evidence** (`SOUNDNESS.md:52,166–175`). `tight` proves zero queries, perfect correctness and advantage ≤ 1/d for the single-use algebraic variant with T=N>2f₀, finite field, injective encoding and distinct nonzero points (`Tight.lean:169–178`). `clear` requires at least one honest server and ignored honest-client messages for its upper bound. `hashed` gives n/d for n queries. `three_needed` and `three_suffices` cover two and three passwords in specific restricted examples (`Examples.lean:88–94,144–179`). `TightPins.lean:35,85–98`, `LearnerPins.lean:134–168` and `lean/Witness/Lemmas.lean:51–57` give edge tests. `lean/Witness/Full.lean:37–48,184–214,241–254` supplies full-game examples, including the 32-query projection and six-server example. `opened_meets` proves the budget and recovery. The corruption count in `full_opened` is an upper bound of two.

### Two-round tickets

* **Recovery** (`README.md:63–85`, `SOUNDNESS.md:62`). For T ≥ 1, a supplied T-set, fresh session, counts below B on the set and one common unmarked index, the correct password yields the setup key for every oracle and setup draw. See `Tickets.lean:76–108,111–155`, `Correct.lean:103–130,145–248`. The inductive `Scheme.Recovers` certifies a finite honest run, with no numeric round index (`Game.lean:229–240`). Two rounds, or three when index reconciliation is needed, are justified from the transitions. No liveness against arbitrary scheduling follows.
* **Advantage** (`README.md:85–91`, `SOUNDNESS.md:59–61`, `writeup/tickets.tex:68–70`). With f<T, finite abelian group V, nonempty finite D and PRF key space, `word : D ↪ W`, correct index m₀, and pointwise injectivity of the index-to-word map at each password, `Within` and an ε bound for every named PRF hybrid on both challenge bits imply `Adv ≤ G + (2qH+qS+3qU)/v + 2(N−f)ε`. This allows retries under the typing restriction. See `Tickets.lean:124–155,186–210` and `TicketsProof.lean:115–139`. The proof derives finiteness of I using a password and injectivity at lines 119–121.
* **Oracle specialization.** Nonempty oracle answer types and `∀ key st, (A key st).Queries n` allow `ε = (1+choose(N,T)L(2T+1)+n)/|Key|`. See `Hashed.lean:63–65,111–119` and `Secure.lean:42–49`. The full-game theorem instantiates an advantage term. It makes no claim about a particular hash implementation.

### One-round sharing

* **Recovery and algebra** (`README.md:43–51`, `SOUNDNESS.md:45,53`, `writeup/oneround.tex:52–61`). For a finite field, injections for indices and evaluation points, nonzero points, `2f₀<T`, honest fresh sessions and counts below B, recovery returns the setup key. See `Sharing.lean:12–18,64–124`, `SharingAlgebra.lean:65,89,106–123` and `Correct.lean:64–98`. The interpolation and cancellation are formal. The separate small-field rank experiments are tests.
* **Advantage** (`README.md:51–59`, `SOUNDNESS.md:46`). In addition to `2f₀<T` and nonzero points, supply a set `star` of size f₀ containing M, a per-index typing map that equals the encoding everywhere or differs everywhere, `card C ≤ qU`, `Within`, and bounds for all specified PRF and hiding hybrids plus the named binder. The hiding bound must be nonnegative. The conclusion is `Adv ≤ G + qH/|F| + (qH+qU)/v + (1+choose(N−f,2))εprf + T qU εhide + εbind`. See `Sharing.lean:208–270`, `SharingSteps2.lean:347–352`, `SharingSteps4.lean:205–238`. The final inequality explicitly uses the client-pool cardinality to bound the hiding term.
* **Corollary 6** (`SOUNDNESS.md:47,90–91`). The substitutions are `Q/|Key|`, `Q/|Rand|`, and `Q²/(2|Γ|)`. The common polynomial is `q = 2+T(choose(N−1,f₀)+T+1)`. The two Q formulas refer to different budgets.

| Scope | Q | Evidence |
|---|---|---|
| Lean, bounded depth of every move tree for every key and corrupted state | `q(n+1)` | `SecureHashed.lean:19–48`, `lean/Challenge.lean:117–130` |
| Paper, separate queries, requests and recoveries | `qH + q(qR+qU)` | `writeup/oneround.tex:101–104` |

The paper expressly reserves its finer Q for the paper proof (`writeup/lowerbound.tex:91–93`). The Lean proof uses the query lemmas for one-query primitives in `HashCommitProof.lean:286–313` and the bounds at lines 110–111,124–125,167–170. Binding accounts for two verification calls. The oracle domains and concrete commitment completeness are in `HashCommit.lean:12–18,25–37`.

### Results shared by the protocols

* `Tickets.right_key` and `Sharing.right_key` give `Pr(wrong) ≤ (qH+qU)/v` for each challenge bit, any typing maps and f<T under `Within`. The flag is accumulated over the run before output masking (`Game.lean:186–193`). This permits refusal. No PRF or hiding/binding advantage bound occurs in these statements (`Secure.lean:64–68,96–101`, `TicketsKey.lean:140`, `SharingSteps1.lean:230`).
* `Tickets.capped` and `Sharing.capped` bound **actual answers** by `B(N−f)` pointwise (`Correct.lean:15–59`, `Secure.lean:72–79,116–121`). Thus one can select this budget. An arbitrary loose input qS need not be that small. The matching schedule for the resulting floor is argued and computed separately (`SOUNDNESS.md:50,63`).
* `Scheme.Game.advantage_coins` gives an upper bound by the uniform mean over fixed coins. `wrong_coins` gives equality for the corresponding probabilities (`Coins.lean:10–22`). This is the finite initial-coin statement. The broader result attributed to note 000222 in `SOUNDNESS.md:133–135` is external to this build.
* The examples `Tickets.guess_wins` and `Sharing.guess_wins` certify lower estimates **within 1/v** of 1/d at their specific parameters (`EvidenceTickets.lean:146–147`, `EvidenceSharing.lean:140–141`). The words “first term ... reached” at `SOUNDNESS.md:181` should be read with that correction. The numerical `secure_hashed_example` conclusions use ≤ with error allowances 2⁻⁶⁰ and 2⁻⁴⁷ (`Secure.lean:51–62`, `SecureHashed.lean:50–64`). [CheckScope.lean](CheckScope.lean#L26) separately proves the strict inequalities for the actual error expressions at the stated maxima. This substantiates the wording “below” in `SOUNDNESS.md:182`.

## 2. What is assumed and where it is disclosed

| Assumption | How Lean represents it | Disclosure |
|---|---|---|
| A1, classical random oracle | An inductive deterministic query tree and a finite average over entire dependent functions. `Model.lean:12–33,55–63`, `Oracle.lean:12–16`. The generic `Game.oracle` is a map from Ω. The actual protocol games choose the stated products of oracle tables (`Tickets.lean:181–197`, `Sharing.lean:152–164`). | Explicit, `SOUNDNESS.md:23,101,133,150–152`. The model itself supplies independence and uniformity. |
| A2, ideal channels | Fresh separate session identifiers, restricted delivery, observation and refusal rules (`Game.lean:87–127,150–193`). Honest ticket requests are entirely visible and sharing labels are visible (`Tickets.lean:159–177`, `Sharing.lean:128–146`). | Explicit idealization, `README.md:15–17`, `SOUNDNESS.md:102,133,153`. The extra visibility and coupled delivery are detailed in `lean/README.md:69–76`. No channel or signature implementation is checked. |
| A3, corruptions | M is a parameter fixed before the run. The adversary receives only the setup values indexed by M and controls corrupt replies. Servers have no interaction primitive (`Game.lean:44–63,71–79,165–179,197–213`). | Explicit, `SOUNDNESS.md:103,152`. No adaptive or client corruption theorem. |
| A4, setup, password and errors | A single name, one setup, uniform password and independent comparison key. The false world reuses that same random key for every successful output. `Game.lean:197–220`, `writeup/tickets.tex:11–15`. Encodings are embeddings, typing maps are chosen by index. | Explicit, `SOUNDNESS.md:46,60,64,104`, `lean/README.md:75–79`. Erasure and independent passwords across names are real-world conditions. |
| A5, sampling, tests, encodings | Finite setup and client coins, one draw per client identifier, deterministic servers. Tagged domains, typed sets, embeddings and prescribed checks replace byte parsing (`Game.lean:38–63,200–213`, `Sharing.lean:12–18,96–124`, `Tickets.lean:90–108,125–155`). | Explicit, `SOUNDNESS.md:105,116,131–135`. The paper-to-type correspondence is trusted. No entropy source or serialization audit. |
| A6, PRF | Bounds on `prfAdv` for the quantified hybrids, with shared access to the further oracle (`Primitives.lean:49–65`). | Explicit, `SOUNDNESS.md:59,89–91,106`. Small ε is conditional for generic F. |
| A7, commitments | Perfect honest opening for **all** oracles, contexts, values and randomness is a structure field `complete`. Single-challenge hiding and binding to distinct values across possibly different contexts are separate games (`Primitives.lean:39–44,70–94`). | Hiding and cross-context binding are explicit at `SOUNDNESS.md:107`. Perfect completeness is implicit in A5 and the cited definition at line 125, absent from A7's short wording. It is proved by construction for `hashCom` (`HashCommit.lean:12–18`). |
| A8, persistent state | A single transition updates session and server state. No fork, rollback, or non-atomic replica move exists. Counts grow on service and ticket marks persist (`Game.lean:150–155`, `Tickets.lean:90–108`, `Sharing.lean:96–108`). | Explicit, `SOUNDNESS.md:108,154`, `README.md:123–127`. Marks matter for ticket security, counters for the cap. |
| A9, real channel | ML-KEM, authenticated encryption and nonce handling lie outside `Scheme.Game`. | Explicit paper sketch only, `SOUNDNESS.md:65,92,109`, `README.md:119`. |

### Accounting details that affect interpretation

1. **Query depth.** `Alg.Queries` quantifies over every continuation, including paths inconsistent with a single oracle. `Protocol.Queries` sums separate uniform bounds over all inputs, including arbitrary memory and replies (`Model.lean:29–33,49–53,75–76`). This is stronger than counting queries on successful traces. The honest correctness premise is per password. Restricted `recoveries` is zero exactly when the send trees agree for all honest message vectors, otherwise one (lines 78–80).
2. **No universal finite-state assumption.** Finite domains of averaging are required. The unrestricted types of messages, memory and session data and natural-number session names need not all be finite. `Scheme.Game.Adversary` is deterministic. Branching paths terminate structurally. `Within` quantifies over both bits and every draw. The game in the conclusion uses `fun _ => True`. Only auxiliary reductions stop at budgets (`Game.lean:32–36,198–225`, `Tickets.lean:204–210`, `Sharing.lean:208–214`). The separate learner budget and unfinished case are disclosed at `SOUNDNESS.md:139–146` and `lean/basis.txt:1–3`.
3. **Counters differ.** `Run.answers` counts served last-round requests made by the adversary. Honest deliveries can spend capacity without entering that list. `Run.hashes` counts only `Counted` queries, H₁/H₂ for tickets and H₂ alone for sharing. A test requires a last request and no refusal. Malformed nonrefusals may count (`Game.lean:121–136,165–193`, `lean/README.md:77–78`). These counters differ from total moves and the number of client names. The paper uses starts for sharing and line-5 runs for tickets (`writeup/oneround.tex:52`, `writeup/tickets.tex:68`).
4. **The premise on C matters.** `Sharing.secure` and `Sharing.secure_hashed` require `card C ≤ qU` independently of `Within`. [CheckScope.lean:8–16](CheckScope.lean#L8) proves that for any nonempty client pool a constant decision tree satisfies `Within A 0 0 0` while `card C ≤ 0` is false. Thus the latter does not follow from counting tests. This is disclosed at `lean/README.md:52` and visible in `Secure.lean:105`, `SecureHashed.lean:20`. It is easy to miss in `SOUNDNESS.md:46–47`. The example falsifies only a proposed implication between premises.
5. **Degenerate instances.** `Pr` has mass zero on an empty type ([CheckScope.lean:18–20](CheckScope.lean#L18)). Both `right_key` theorems allow empty D or an empty auxiliary oracle space. Generic `Tickets.secure` requires a nonempty D but allows empty auxiliary answer types. This can make some instances trivial. The lower bounds require nonempty answer types and d ≥ 2. Both hashed advantage statements require nonempty answers and dictionary. Likewise `T>N` leaves no `Sets Server T`, and zero capacity or zero tickets can eliminate a recovery premise. Honest correctness requires an actual set and sufficient resources. These edge cases do not make the principal statements globally vacuous.

### Trust boundary

`SOUNDNESS.md:111–127` separates the kernel and Mathlib (T1), the meaning of formal statements (T2), Python and its outputs (T3), and symbolic modeling and search (T4). Statement fingerprints track change. They do not establish semantic agreement with the paper. The search uses ideal primitives, a random modular calculation and state hashes, with possible collisions. Its reported size and cost limits are in `SOUNDNESS.md:118,137,155`. The sample code is illustrative, with the seeded generator and operational limits stated at line 156.

## 3. Findings with executable checks

### F1 · Documentation error in mutation accounting

`SOUNDNESS.md:196` correctly reports **188** edits that break only another proof. Lines 198–203 then refer to 187 and list 170 + 5 + 11 + 1. The source record `results/mutants-lean.txt:7–2600` contains 2,594 tab-separated edits. Its summary at line 2601 agrees with the independent recount. The data explain the discrepancy exactly.

| Group | Source lines in `results/mutants-lean.txt` | Recount |
|---|---|---:|
| Eight protocol statements plus `lower_bound_full` | 162–786 and 1419–1523, filtering field 3 for `proof` and grouping by field 1 | 139 + 31 |
| Named reduction definitions | 1385, 1940, 2098, 2100, 2104 | 5 |
| `Scene.Pr_not_done`, `Scene.Pr_meets`, `advantage_full`, `tight` | 1284, 1286, 1307, 1311, 1400, 1404, 2570, 2573, 2576, 2577, 2579, 2598 | 3 + 1 + 2 + 6 = **12** |
| `Sharing.value` | 1772 | 1 |

The corrective edit would change 187 to 188 at line 198 and 11 to 12 at line 202. [inventory.log](inventory.log) provides all row numbers. [Additional.lean](Additional.lean#L18) checks the totals. This was a recount of stored data, without re-running the mutation campaign.

### F2 · One impossible witness combination

`OneRound.Witness.Sharing.secure` in `lean/Witness/Security.lean:105–117` has `hf : f = 1 ∨ f = 3`, `star : Sets Server f`, and `sub : M ⊆ star.1`. The middle conclusion at line 113 assumes nine servers and `#M = 3`. That implication is vacuous **when f = 1** because then `#M ≤ 1`. The parameter f here occupies the f₀ slot (`lean/Witness/Security.lean:85–87`). [Additional.lean:7–11](Additional.lean#L7) proves the incompatibility. The implication can apply for f = 3. The note describes edge coverage, without claiming every Cartesian combination (`lean/README.md:62`). This is a test-coverage qualification. The main proof is independent of `Witness.Security`, which itself accepts the claim as an argument at line 105.

### F3 · Strict comparison needs the error terms

The short descriptions in `lean/Challenge.lean:11,21` and `LowerBoundFull.lean:194–196` say the bound passes or beats the baseline. Subtracting the baseline from the guaranteed value gives `1/(32d) − (1−π) − 2/|K|`. At d=2, π=1, |K|=128 the guarantee equals 1/2 exactly ([CheckScope.lean:22–24](CheckScope.lean#L22)). That equality concerns the formula alone. It does not upper-bound the actual advantage. `SOUNDNESS.md:167` qualifies the strict comparison, and `lean/Witness/Bounds.lean:66–81` assumes pointwise recovery and more than 64d keys for its strict versions. The displayed inequalities and their constants agree with the paper.

### Proof simplification

[Additional.lean:13–16](Additional.lean#L13) provides a shorter proof of `OneRound.Pr_mono` (`Prob.lean:49–53`) with the same premises, using `expect_le_expect`, `split_ifs` and `grind`. This removes local case handling. No dramatic simplification of a central proof was established. A one-line invocation of an already proved result in `Solution.lean` would not reduce its dependencies.

## 4. Remaining claim inventory

These rows complete the README and SOUNDNESS claim ledger. “Paper” and “tested” describe the note's stated basis. I compared the central statements with the cited TeX passages. I did not independently certify paper-only arguments, outside references, or implementation security.

| Source | Claim and evidentiary status |
|---|---|
| `README.md:5–19,29–37`, `SOUNDNESS.md:33–39,48,150–152` | The target is one guess per T−f answers, with an alternative allowance of one extra guess per honest recovery. The asymptotic exclusion for polynomial q and dictionary sizes ≥2 or ≥3, extension to error ≤1/128, fully black-box hash/PRF exclusion, client choice of S, session-name conditions, finite-domain justification and exceptions for very large dictionaries are paper arguments. See `writeup/lowerbound.tex:65–80,93`. The numerical comparison at 128 bits, q ≤ 2¹⁰ and d ≤ 2⁶³ is labeled computed. |
| `README.md:8,43–59`, `SOUNDNESS.md:48,51–53,183,186` | For fixed N the claimed exact threshold T>2f₀ combines the formal inequalities with asymptotic reasoning (`writeup/oneround.tex:109–116`). The construction uses degree T−1 and f₀ shares, per-label pseudorandom values and pair masks. Polynomial resource conditions, the count of `choose(N−1,f₀)+N−1` stored keys, coverings, larger coalitions, hash commitment lengths, changed contexts, resets, multiple names and hashed passwords are analysis or extensions. The approximate Q/2¹¹⁶ term is computed. Rank and sum checks for selected fields of sizes 4–101 and N≤9 are tests. |
| `README.md:9,63–95,123–127`, `SOUNDNESS.md:62–66,154,183–185` | Tickets are provisioned per set, support restricted retries, and can be exhausted. Greedy attainment of the cap immediately after setup under the stated ticket condition, randomized typing errors, multiple names and the statement for T corruptions are paper claims. Refill and the affine variant have sketches and model tests. No proof of continued availability, blame assignment or password-only security is claimed. |
| `README.md:97–125`, `SOUNDNESS.md:65,75–76` | Computed costs per server assume 16-byte names and values, 32-byte commitments and N,L ≤ 16. The headline 102 B is 18+51+17+16 for four moves, with up to 52 B extra for reconciliation. The one-round figure is 178 B at T=3. Doubled values give 182 B and 338 B respectively. Ticket storage for L tickets per set is `16 L choose(N−1,T−1)` bytes for the correction values. See `writeup/tickets.tex:105`, `writeup/oneround.tex:135`. The 1.3/3.5 kB channel estimates, setup replay handling and recovery-channel security sketch are outside Lean. Prior schemes' size and security comparisons are attributed estimates, including caveats about compilation and security levels. |
| `README.md:129–144`, `SOUNDNESS.md:72–74,118,155–156,205–213` | Reported tests cover 41 bounded parameter sets (N≤4), 152 detections in 177 deliberate changes, agreement on 29 parameter sets and 73 scenarios, and Python/C agreement with sanitizer checks. The test sensitivity claims cover 94 program edits, 11 C faults and 1,896 small mutations (1,735 refused, 29 timeouts, 132 explained). The search uses limited enumeration and random walks. No outside vectors or program-to-Lean equivalence tests are claimed. Source `results/check-full.txt:7–21` records the run. |
| `SOUNDNESS.md:166–196`, `lean/claims.txt:7–25` | The examples, modified protocols, scheduling cases and definition checks are actual Lean declarations. They include `Tickets.replay_wins`, `Tickets.noCheck_wrong` and `Sharing.twice_wins` for deliberately altered definitions (`EvidenceTickets.lean:168,233`, `EvidenceSharing.lean:162`), observation and counting examples (lines 189–223 and 182 respectively), and the eight modules ending in `Pins`. They test selected consequences of definitions. They cannot certify that the definitions fully express the intended problem. Mutation counts are empirical. |
| `README.md:137–144`, `SOUNDNESS.md:133–137` | The general game, simulation lemmas, heavy-query learner and symbolic search are presented as reusable. For example, `Play.lean:181,261,269,287` contains event, simulation and hybrid lemmas. Portability to another protocol requires its own model. Claims about VCVio in note 000222 are outside this note. |

## 5. Reproducibility and command output

I compiled the note from a copy of `lean/` under [build/](build/). [inventory.tsv](inventory.tsv) lists every original Lean path, line count, theorem/lemma count, SHA-256 and module description. [prepare.py](prepare.py) checks byte equality with the original and examines every source line. [declarations.txt](declarations.txt) indexes declarations. The detailed semantic comparison focused on the definitions, exports, supporting proof steps and witnesses above. This was not a manual rederivation of each tactic.

The requested Lake build was attempted inside the copy. The initial failure was dependency resolution. The following is from [build.log](build.log).

```text
$ lean --version
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
$ lake --version
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
$ lake build
info: mathlib: cloning https://github.com/leanprover-community/mathlib4
fatal: unable to access 'https://github.com/leanprover-community/mathlib4/': Could not resolve host: github.com
error: external command 'git' exited with code 128
lake build exit=1
```

[env.sh](env.sh) puts the isolated output directory first, then the existing compiled dependencies under `<local_path>`. [compile.py](compile.py) verifies all nine dependency HEADs against `lean/lake-manifest.json`, orders local imports and calls Lean on each file with `lean/lakefile.toml:3` options. Mathlib HEAD matched the pin at line 8. Cached dependency binaries were trusted, without rebuilding Mathlib. [compile.log](compile.log) records per-module exits and timings. Some parallel log lines interleave.

```text
$ source env.sh
$ python3 -u compile.py
pinned mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 True
$ lean -j2 -DautoImplicit=false -DrelaxedAutoImplicit=false -DsynthInstance.maxSize=1024 -o ../obj/OneRound/Model.olean OneRound/Model.lean
OneRound.Model exit 0 33.1s
...
Solution exit 0 2.9s
PASS 68 modules
$ python3 prepare.py
Counter({'lines': 12838, 'theorems': 742, 'files': 68})
mutation record 2594 Counter({'witness': 1691, 'ill-formed': 712, 'proof': 188, 'survived, explained': 3})
```

The 742 count is a source-pattern count of theorem/lemma declarations, distinct from compiled constants or registered claims. The source scan found **no** `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, `unsafe`, or `#print axioms` directives. The lone token `partial` is prose about partial oracles at `Oracle.lean:3`. Seven ticket proof files turn off only the unused-section-variable linter, listed in [inventory.log](inventory.log). Ordinary `decide` occurs, for example at `lean/Witness/Full.lean:214`.

[Audit.lean](Audit.lean) imports Solution and the five Witness modules. It uses `#check @...` and `#print axioms` for the ten direct theorems plus the 242 lock entries, substituting their solution theorems for the ten proposition definitions. Among those 252 declarations, 244 use all three standard axioms, four use a proper nonempty subset, and four use none. All ten direct exports and all ten solution wrappers use exactly the three standard axioms. [axioms.log](axioms.log) contains the complete output. The formatting option in the initial audit harness was corrected to `format.width` before the successful run.

### Dependency scan and replay

I copied the repository's `../../tools/lean/Scan.lean`, `Replay.lean` and `note.py` into the evidence directory. Only the local copy of `note.py:11` was adjusted to leave the stack limit unchanged after macOS rejected its stack-limit call. Its hash logic is unmodified. I used [native.sh](native.sh) and [check-native.sh](check-native.sh) for the recorded scan and replay. They compile the **inspection tools** with `leanc`. No proof uses `native_decide`. The tools emitted a deprecation warning about `Environment.replay` and a linker search-directory warning ([native.log](native.log)). Both exited successfully. The replay imports dependencies and re-adds the note's declarations to the Lean kernel. It provides no independent replay of Mathlib.

Selected output from [checks.log](checks.log), [summary.log](summary.log), [scope.log](scope.log), and [additional.log](additional.log) follows. The working directory is the evidence directory. To repeat the checks with the same cache, run `source env.sh`, then `python3 -u compile.py` to regenerate object files if needed, then `bash verify.sh`. The [verification script](verify.sh) runs the final checks and generates [verify.log](verify.log).

```text
$ source env.sh
$ python3 prepare.py
$ lean Audit.lean > axioms.log
$ bash native.sh
$ bash check-native.sh
Scan exit=0
modules scanned 68
claims.lock 242 actual 242 matching 242
faults []
unsafe declarations 12
Lean kernel replay exit=0 for 68 modules
$ python3 summarize.py
Statement recursion ['OneRound.Alg.Queries', 'OneRound.Pins.asks', 'OneRound.Scene.learn']
Source comparisons passed 68
Axiom outputs 252
Locked proof index 242
$ lean CheckScope.lean
187
188
'Audit.within_does_not_require_small_pool' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.empty_mass' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.equal_threshold' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.tickets_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.sharing_slack' depends on axioms: [propext, Classical.choice, Quot.sound]
$ lean Additional.lean
'Audit.excluded_branch' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.mono_short' depends on axioms: [propext, Classical.choice, Quot.sound]
'Audit.mutation_totals' does not depend on any axioms
```

The 12 entries listed as unsafe are all generated `._unsafe_rec` helpers for recursive definitions, including `Alg.run` and `Alg.Queries` (`Model.lean:25–33`). Their complete names are in [summary.log](summary.log). The scanner separates this module inventory from the dependency walk ([Scan.lean:185–195](Scan.lean#L185), [lines 575–600](Scan.lean#L575)). No unsafe, replaced, opaque or extra-axiom mark occurs in the dependency data. The only mark kinds were search and numeric recursion. The three numeric names under statements agree with `lean/basis.txt:1–3`. See [raw scanner output](native.jsonl), [per-claim hashes](locks.tsv) and [summary checks](summarize.py).

The [theorem index](theorem_index.md) maps all 242 registered names to source locations and exact Lean output. [Supporting signatures](supporting_signatures.md) collects all 20 other named claims from `lean/claims.txt:2–6`. These artifacts distinguish proofs of theorems from witnesses that accept the primary proposition as a premise.

The source's own `results/check-full.txt:22–35` additionally reports 164 planted faults, 44 sound cases and 4,378 declarations accepted by con-leche and nanoda. I did not rerun those external kernels, the paper build, Python/C tests, search, or mutation suite. No such result is counted as a fresh check. This note has Lean files, so the no-Lean script-audit fallback did not apply.

## Appendix A · Exact main signatures

These are the source declarations from `lean/Challenge.lean:6–134`, with comments removed. The original notation and quantifiers are retained. `lean/Solution.lean:6–28` follows. The direct proofs’ elaborated signatures and axiom output are in [axioms.log, lines 1–182](axioms.log#L1).

### `lean/Challenge.lean`

```lean
open scoped Classical
open Finset Fintype

namespace OneRound.Claim

def lower_bound : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ}, P.Queries q → 1 ≤ q →
    f₀ < Fintype.card Server → Fintype.card Server ≤ 2 * f₀ → 2 ≤ Fintype.card D →
    (∀ pw, π ≤ Pr (P.Recovers pw)) →
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage

def lower_bound_recoveries : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)]
    {Server D K : Type} [Fintype Server] [Fintype D] [Fintype K] [Nonempty K]
    (P : Protocol Y Server D K) {q f₀ : ℕ} {π : ℝ}, P.Queries q → 1 ≤ q →
    f₀ < Fintype.card Server → Fintype.card Server ≤ 2 * f₀ → 3 ≤ Fintype.card D →
    (∀ pw, π ≤ Pr (P.Recovers pw)) →
    ∃ M : Finset Server, M.card ≤ f₀ ∧ ∃ A : P.Adversary M, A.Queries (2 ^ 28 * q ^ 3) ∧
      (A.recoveries + 1 + 1 / 32) / Fintype.card D - (1 - π) - 2 / Fintype.card K ≤ A.advantage

namespace Tickets
open OneRound.Tickets

def correct : Prop :=
  ∀ {X : Type} {Y : X → Type} {Server : Type} [Fintype Server] {W V Key : Type} [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ}, 1 ≤ T →
    ∀ (O : Oracle (Value Y Server W V Key T L)) (pw : W) (r₀) (S : Sets Server T)
      (marks : Server → Finset (Ticket Server T L)) (count : Server → ℕ), (∀ k ∈ S.1, count k < B) →
    ∀ j : Fin L, (∀ k ∈ S.1, (S, j) ∉ marks k) →
    (scheme Y Server W V Key T L B).Recovers O ((setup pw r₀).run O).2 pw () ((setup pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => ((marks k, count k), ∅)

def secure : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {W V Key : Type} [Fintype W] [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ} {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W}
    {typed : I → D → W} {qS qH qU : ℕ}, #M < T →
    ∀ m₀ : I, typed m₀ = word → (∀ m m' pw, typed m pw = typed m' pw → m = m') →
    ∀ A : (game B F M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ {ε : ℝ}, (∀ real J k, prfAdv F (hybrid F (keys A qS qH qU real) J k) ≤ ε) →
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ε

def secure_hashed : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {W V Key : Type} [Fintype W]
    [AddCommGroup V] [Fintype V] [Fintype Key] [Nonempty Key] {T L B : ℕ} {word : D ↪ W} {typed : I → D → W}
    {qS qH qU : ℕ}, #M < T →
    ∀ m₀ : I, typed m₀ = word → (∀ m m' pw, typed m pw = typed m' pw → m = m') →
    ∀ A : (game (Y := Both Y fun _ : Key × Input Server V T L => V) B hashPRF M C word typed).Adversary,
    Scheme.Game.Within A qS qH qU → ∀ {n : ℕ}, (∀ key st, (A key st).Queries n) →
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + (2 * qH + qS + 3 * qU) / card V +
      2 * (card Server - #M : ℕ) * ((1 + (card Server).choose T * L * (2 * T + 1) + n : ℕ) / card Key)

def right_key : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] {W V Key : Type} [Fintype W] [AddCommGroup V] [Fintype V]
    [Fintype Key] [Nonempty Key] {T L B : ℕ} {F : Key → Input Server V T L → Alg Y V} {word : D ↪ W}
    {typed : I → D → W} {qS qH qU : ℕ}, #M < T →
    ∀ A : (game B F M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ real : Bool, Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V

end Tickets

namespace Sharing
open OneRound.Sharing

def correct : Prop :=
  ∀ {X : Type} {Y : X → Type} {Server : Type} [Fintype Server] {F V Key : Type} [Field F] [Fintype F] [Fintype Key]
    [Nonempty Key] {π : Params Y Server F}, 2 * π.f₀ < π.T → (∀ k, π.point k ≠ 0) →
    ∀ (O : Oracle (Value π V Key)) (pw : F) (r₀ r) (S : Sets Server π.T) (count : Server → ℕ),
    (∀ k ∈ S.1, count k < π.B) →
    (scheme π V Key).Recovers O ((setup π pw r₀).run O).2 pw r ((setup π pw r₀).run O).1
      (.fresh S) (fun _ => none) fun k => (count k, false)

def right_key : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] {Server : Type} [Fintype Server] {M : Finset Server}
    {C D I : Type} [Fintype C] [Fintype D] {F V Key : Type} [Field F] [Fintype F] [Fintype V] [Nonempty V]
    [Fintype Key] [Nonempty Key] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F} {word : D ↪ F}
    {typed : I → D → F} {qS qH qU : ℕ}, #M < π.T →
    ∀ A : (game π V PRF M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ real : Bool, Pr (fun ω => (Scheme.Game.result A real ω).2.wrong) ≤ (qH + qU) / card V

def secure : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {F V Key : Type} [Field F] [Fintype F]
    [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key] {π : Params Y Server F} {PRF : Key → Label π → Alg Y F}
    {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ}, 2 * π.f₀ < π.T → (∀ k, π.point k ≠ 0) →
    ∀ star : Sets Server π.f₀, M ⊆ star.1 → (∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) → card C ≤ qU →
    ∀ A : (game π V PRF M C word typed).Adversary, Scheme.Game.Within A qS qH qU →
    ∀ {εprf εhide εbind : ℝ}, (∀ J n, prfAdv PRF (hybrid PRF (keys A qS qH qU star) J n) ≤ εprf) →
    (∀ J i, hideAdv π.Com (hider A qS qH qU star J i) ≤ εhide) → 0 ≤ εhide →
    bindAdv π.Com (binder A qS qH qU star) ≤ εbind →
    Scheme.Game.advantage A ≤ (qS / (π.T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * εprf + π.T * qU * εhide + εbind

def secure_hashed : Prop :=
  ∀ {X : Type} {Y : X → Type} [Fintype X] [∀ x, Fintype (Y x)] [∀ x, Nonempty (Y x)] {Server : Type} [Fintype Server]
    {M : Finset Server} {C D I : Type} [Fintype C] [Fintype D] [Nonempty D] {F V Key Ctx Rand Γ : Type} [Field F]
    [Fintype F] [Fintype V] [Nonempty V] [Fintype Key] [Nonempty Key] [Fintype Ctx] [Fintype Rand] [Inhabited Rand]
    [Fintype Γ] [Nonempty Γ] {T f₀ B : ℕ} {index : Server ↪ ℕ} {point : Server ↪ F}
    {ctx : Sets Server T → Server → Ctx} {word : D ↪ F} {typed : I → D → F} {qS qH qU : ℕ},
    2 * f₀ < T → (∀ k, point k ≠ 0) →
    ∀ star : Sets Server f₀, M ⊆ star.1 → (∀ m, typed m = word ∨ ∀ pw, typed m pw ≠ word pw) → card C ≤ qU →
    ∀ A : (game (Key := Key) (hashed Y Rand Γ Key f₀ B index point ctx) V domainPRF M C word typed).Adversary,
    Scheme.Game.Within A qS qH qU → ∀ {n : ℕ}, (∀ key st, (A key st).Queries n) →
    let q := 2 + T * ((card Server - 1).choose f₀ + T + 1)
    let Q : ℝ := (q * (n + 1) : ℕ)
    Scheme.Game.advantage A ≤ (qS / (T - #M) : ℕ) / card D + qH / card F + (qH + qU) / card V +
      (1 + (card Server - #M).choose 2 : ℕ) * (Q / card Key) + T * qU * (Q / card Rand) + Q ^ 2 / (2 * card Γ)

end Sharing

end OneRound.Claim
```

### `lean/Solution.lean`

```lean
namespace OneRound.Solution

theorem lower_bound : Claim.lower_bound := @OneRound.lower_bound

theorem lower_bound_recoveries : Claim.lower_bound_recoveries := @OneRound.lower_bound_recoveries

theorem Tickets.correct : Claim.Tickets.correct := @OneRound.Tickets.correct

theorem Tickets.secure : Claim.Tickets.secure := @OneRound.Tickets.secure

theorem Tickets.secure_hashed : Claim.Tickets.secure_hashed := @OneRound.Tickets.secure_hashed

theorem Tickets.right_key : Claim.Tickets.right_key := @OneRound.Tickets.right_key

theorem Sharing.correct : Claim.Sharing.correct := @OneRound.Sharing.correct

theorem Sharing.right_key : Claim.Sharing.right_key := @OneRound.Sharing.right_key

theorem Sharing.secure : Claim.Sharing.secure := @OneRound.Sharing.secure

theorem Sharing.secure_hashed : Claim.Sharing.secure_hashed := @OneRound.Sharing.secure_hashed

end OneRound.Solution
```

### Direct theorem axiom output

```text
'OneRound.Sharing.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Sharing.right_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Sharing.secure' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Sharing.secure_hashed' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Tickets.correct' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Tickets.right_key' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Tickets.secure' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.Tickets.secure_hashed' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OneRound.lower_bound_recoveries' depends on axioms: [propext, Classical.choice, Quot.sound]
```
