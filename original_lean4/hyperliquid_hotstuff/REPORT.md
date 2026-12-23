# Weighted HotStuff three-chain consensus in Lean 4

**Verified with Lean 4.37.1.** The project has no external Lake dependencies, proof holes or custom axioms. [The verification log](results/verify.log) records the build, warning checks, axiom audit and kernel replay.

## Results

| Lean theorem | What it establishes |
| --- | --- |
| [`accountable_safety`](HotStuff/Safety.lean) | Two conflicting commits yield a pair of conflicting blocks with QCs. Their common signers hold at least one-third of total stake. Every one of those signers is Byzantine and the pair exhibits a voting violation. |
| [`byzantine_lower_bound` and `safety`](HotStuff/Safety.lean) | Conflicting commits imply at least one-third Byzantine stake. Strictly less than one-third rules out every conflict, including commits inherited by ancestors. |
| [`lockedQC_monotone`](HotStuff/Replica.lean) | Appending any finite sequence of votes cannot decrease the locked QC's view. |
| [`safeNode_high`](HotStuff/Progress.lean) | Every honest participant passes SafeNode for a proposal on the highest reported QC. |
| [`safeNode_liveness`](HotStuff/Liveness.lean) | From any honest starting log, an honest quorum can commit fresh descendants of the recovered QC at arbitrarily high post-GST views. The command stream is arbitrary. |
| [`Execution.liveness`](HotStuff/Execution.lean) | Every execution satisfying the stated scheduling and delivery conditions commits fresh blocks at unbounded views. `Execution.of_run` constructs such an execution. |
| [`extends_previous`](HotStuff/Liveness.lean) | With strictly less than one-third faulty stake, a fresh commit extends every earlier decision when the log retains the previous signatures and honest histories stay legal. |

## What counts as equivocation

The accountable evidence consists of two signed, conflicting blocks. The proof distinguishes two forms of misconduct.

* **Double voting** means signing distinct blocks in the same view.
* **Violating an earlier lock** means signing a block in a later view whose parent QC is strictly older than the grandparent QC implied by the earlier vote. The two signed blocks expose the violation without access to private replica state.

**Same-view double voting alone does not follow from conflicting commits.** [`Examples.exact_third_fork`](HotStuff/Examples.lean) proves a counterexample. The stake vector is `[2, 1, 1, 2]`. Validators 0, 1 and 2 certify one branch in views 1–3. Validators 1, 2 and 3 certify a sibling branch in views 4–6. Each QC has weight 4 of 6. Validators 1 and 2 sign both branches, reverting to a genesis justification after locking on view 1. No signer double votes in any view. The two honest validators have legal histories. This also shows why safety needs a strict fault bound at the requested inclusive quorum threshold.

[`double_vote_safety`](HotStuff/Safety.lean) proves the narrower conclusion under an explicit extra restriction. Signers outside an exceptional group of weight strictly below one-third must respect the previous grandparent view as a floor for later justifications, even if otherwise faulty. [`Examples.same_view_witness`](HotStuff/Examples.lean) realizes a conflicting pair of commits under that restriction with two of four unit-weight validators double voting.

## Model and proof

[Model.lean](HotStuff/Model.lean) uses a fixed, duplicate-free committee with natural-number weights and positive total weight. Signatures are authenticated log entries. Each identity contributes at most once to a QC, even if a vote appears repeatedly. The quorum test is `2 * total ≤ 3 * signed`. Weighted intersection follows by summing a pointwise bound on membership in two groups.

A block recursively identifies its parent, view and payload. Genesis is trusted. Certification checks a QC for every non-genesis ancestor and requires strictly increasing views. A parent link names the justified block and may skip unsuccessful views. A direct decision requires three certified non-genesis blocks in consecutive views. The tip commits its grandparent and all earlier ancestors.

[Replica.lean](HotStuff/Replica.lean) replays newest-first logs from the oldest vote. An honest vote requires a fresh view, a certified older parent, and either ancestry from the lock or a higher justification. The lock takes the higher of its old value and the proposal's grandparent QC. The highest known QC similarly incorporates the parent. Local legality checks certificates against the supplied record. It abstracts away signature verification and exact packet arrival times.

[Safety.lean](HotStuff/Safety.lean) follows a competing certified branch back toward the earlier decision. At any of the three consecutive views, a different block supplies a same-view fork. An edge that skips below the committed view supplies a lock violation against the earlier tip. Otherwise the competing branch extends the decision. Tree ancestry handles commits inherited from later descendants. Quorum intersection identifies a single common set of culpable signers. Safety uses no timing or leader assumptions.

## Progress assumptions

[Pacemaker.lean](HotStuff/Pacemaker.lean) models synchronized views with timeout length `v + 1` ticks in view `v`. A timely view begins at or after global stabilization time (GST) and allows four message delays for reports, proposal, votes and QC dissemination. Growing timeouts eventually cover any fixed delay bound. Fairness requires arbitrarily late runs of three consecutive honest committee leaders. GST alone gives no such leader guarantee.

Recovery takes the maximum QC from honest reports and starts beyond their last votes. Every honest non-genesis lock has a strictly higher known QC, which resolves ties safely. The concrete run collects only honest votes in timely honest views and waits out other views. It proves each QC from the votes and proves freshness by ruling out an earlier QC for the new block.

The more general [execution interface](HotStuff/Execution.lean) allows Byzantine signatures and intervening votes. It requires retention of signatures, legal honest histories and fresh views. Timely honest leaders use certified parents at least as high as every honest report. Enabled honest votes arrive, and a successful QC passes to the next consecutive timely honest leader. These are protocol and network assumptions. The proof derives vote eligibility, quorum formation and commitment. It does not derive synchronized clocks from a packet-level network or prove transaction inclusion.

## Four-validator progress witness

[`Examples.four_validator_witness`](HotStuff/Examples.lean) uses four unit weights with three honest signers and one silent validator. Leaders rotate by view modulo four. GST is tick 2 and the delay bound is one tick. Views 1–3 time out. Views 4–6 certify three consecutive blocks. The witness checks the resulting log, the lock on view 4 and its commitment. `Examples.fair_rotation` proves that this rotation supplies recurring honest windows.

## Scope and reproduction

The design follows [Chained HotStuff, sections 5–6](https://arxiv.org/pdf/1803.05069). [Hyperliquid's overview](https://hyperliquid.gitbook.io/hyperliquid-docs/hypercore/overview) identifies HyperBFT as a HotStuff variant. Its [staking documentation](https://hyperliquid.gitbook.io/hyperliquid-docs/hypercore/staking) specifies **more than** two-thirds stake. This project uses the requested **at least** two-thirds. The results apply to this formal model. Production HyperBFT code, stake changes, networking and cryptographic implementations are outside the verification scope.

Run `./verify.sh` from the project directory with the pinned Lean toolchain installed. It builds the library, checks every Lean source with `lake env lean -DwarningAsError=true`, runs [Audit.lean](Audit.lean) and invokes `lake env leanchecker` with both default and explicit module selection. The audit prints the main theorems' axiom dependencies and rejects any dependency outside `propext`, `Classical.choice` and `Quot.sound` across all project declarations, including generated ones.
