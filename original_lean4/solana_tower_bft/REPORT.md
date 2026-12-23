# Track 2 · Solana Tower BFT in Lean 4

**Verified with Lean 4.37.1 and Std.** All 44 named theorems passed. The [verification log](results/verify.log) contains the tool versions, build result, individual axiom reports and evaluated traces. The only dependencies reported by `#print axioms` were `propext`, `Classical.choice` and `Quot.sound`. There are no proof holes, custom axioms or native decision procedures.

## Safety result

A conflicting two-thirds vote requires **at least one-third of total stake to break a lock** when the original two-thirds quorum has rooted the block or remains locked through the competing slot. A fresh optimistic quorum in well-formed towers automatically has this protection through slot `a + 2`, inclusive.

**An earlier optimistic confirmation alone cannot give the same guarantee indefinitely.** The executable counterexample below has two conflicting quorums of 100 out of 150 and only 7 units of stake breaking a lock. The model uses the requested inclusive thresholds. This is a statement about the modeled rules.

| Lean theorem in [Safety.lean](Tower/Safety.lean) | Hypotheses and conclusion |
| --- | --- |
| `Replay.rooted_safety` | At least two-thirds have rooted A or descendants. A later two-thirds vote on conflicting B implies at least one-third offending stake. |
| `Replay.live_safety` | The same bound holds if two-thirds of the initial stake certify A by roots or votes whose deadlines cover B. |
| `Replay.fresh_safety` | Well-formed initial towers and B at most two slots after A suffice with initial optimistic support. |
| `Replay.no_conflicting_confirmation` | Under either rooted or live protection, less than one-third offending stake excludes confirmation of B. |
| `Replay.optimistic_accountability` | At arbitrary horizons, at least one-third either breached a lock or initially supported A with protection falling short of B. The union counts each validator once. |
| `Replay.switch_safety` | A 38% alternative proof drawn from signed histories against a quorum protected through the evidence horizon requires at least 7/150 offending stake. The proposed switch may occur later. |

A root here is a validator's permanent commitment. The network-level rooted hypothesis requires a stake quorum of such commitments. The proof uses one fixed, positive stake distribution with distinct validator IDs. A replay starts at each validator's initial tower and records subsequent signed slots through the competing slot. The second quorum counts distinct signers of that slot. For the evidence theorem, each counted candidate must be present in its signer's history. Histories and initial commitments are inputs assumed to reflect the signed record.

[Audit.lean](Tower/Audit.lean) computes an offense by replaying each history. A vote fails if it leaves a root or a vote surviving the expiration loop. This is the model's slashable lockout offense. It excludes mere quorum overlap and does not assert that a deployed chain enforces a penalty. `valid_run_clean` proves every accepted run passes. `protection_persists` shows that a live vote survives with a nondecreasing deadline or is promoted. Induction over intervening votes then gives `conflict_breaches`. The weighted sum proof charges the overlap to these computed offenses. For total stake T, the minimum overlaps are

- Two quorums give `2T/3 + 2T/3 − T = T/3`.
- A quorum and a switch proof give `2T/3 + 38T/100 − T = 7T/150`.

Lean uses exact integer inequalities throughout. `switch_gt_third` proves the 38% test implies strictly more than one-third.

## Tower semantics and growth

[Model.lean](Tower/Model.lean) represents votes as slot and confirmation count, newest first. A vote with count c locks through `slot + 2^c`. A step checks increasing slots, root and surviving-vote ancestry, and the switch test against the pre-pop tip. The pop loop stops at the first live vote. If 31 entries survive, the oldest becomes the new root. Earlier roots remain in an archive. The new vote starts at count 1.

[Invariants.lean](Tower/Invariants.lean) proves the following properties.

- `step_strict`, `step_well` and `run_well` prove strict slot growth, decreasing slots and increasing counts down the stack, ancestry, and counts and height bounded by 31.
- `duration_strict` proves strict growth in the count. `step_growth` identifies the actual successor of each retained entry. If its new one-based depth exceeds its count, the count increases by one, the duration doubles and the deadline strictly increases. Otherwise the vote is unchanged. This distinction matters during rebuilding.
- `depth_bound` and `step_promotes` show that promotion occurs at count 31 and strictly extends all previous roots.

The implementation follows the archived Solana [vote state and inclusive endpoint](https://github.com/solana-labs/solana/blob/master/sdk/program/src/vote/state/mod.rs#L88-L101), [root promotion](https://github.com/solana-labs/solana/blob/master/sdk/program/src/vote/state/mod.rs#L483-L513) and [pop and reinforcement rules](https://github.com/solana-labs/solana/blob/master/sdk/program/src/vote/state/mod.rs#L696-L720). The requested `≥ 38%` comparison admits equality. The archived [consensus code](https://github.com/solana-labs/solana/blob/master/core/src/consensus.rs#L939-L950) uses a strict floating-point comparison. The [optimistic confirmation proposal](https://github.com/solana-labs/solana/blob/master/docs/src/proposals/optimistic-confirmation-and-slashing.md) discusses the smaller safety margin associated with switching.

The abstraction uses natural numbers, one block per slot, and a tree with linearly ordered ancestors. Each validator may supply one alternative candidate conflicting with the last vote and strictly between that vote and the proposed slot. The model abstracts away full candidate selection, fork choice, duplicate blocks, stake changes, signature verification, network delivery, rewards and machine overflow. It does not establish refinement of a production validator.

## Checked witnesses

[Examples.lean](Tower/Examples.lean) checks the executions by kernel reduction with `decide`. [Verify.lean](Verify.lean) also prints representative values.

1. Voting at 2, 3, 4, 7, 8 pops slot 4 at 7. Slot 3 survives at its inclusive deadline with count 2, then reaches count 3 at 8. Slot 2 reaches count 4.
2. Voting at every slot from 2 through 33 roots slot 2 and leaves 31 votes, from (33, 1) to (3, 31). At slot 2³² every remaining vote expires. The root still rejects a conflicting vote.
3. The early conflict witness reaches the exact one-third bound with 50 of 150 stake violating locks. The switch witness reaches the exact 7/150 bound.

### Counterexample after expiration

Slot 1 conflicts with the branch containing slots 2 and 4. The four validators behave as follows.

| ID | Stake | Initial vote | Later votes | Audit |
| --- | ---: | --- | --- | --- |
| 0 | 7 | 1 | 2, 4 | Breaks the slot 1 lock at 2 |
| 1 | 43 | 1 | 4 | Waits for expiration and switches legally |
| 2 | 50 | 1 | None | Clean |
| 3 | 50 | None | 2, 4 | Clean |

Slot 1 gets 100 stake. IDs 0 and 3 provide 57 signed stake on slot 2, exactly 38%. ID 1 cannot switch at 3 even with that proof. At 4 the lock has expired and the switch succeeds. Slot 4 gets 100 stake. Only ID 0 failed the audit. `tight_switch`, `evidence_signed`, `switch_boundary` and `expired_counterexample` check the evidence, boundaries, honest runs and totals.

## Reproduce

From this directory, run `./verify.sh`. It builds with Lake, rechecks each source with Lean warnings treated as errors, scans for proof holes and custom axioms, checks the axiom reports against the standard allowlist, and writes [results/verify.log](results/verify.log). To inspect just the proof audit and witnesses after `lake build`, run `lake env lean Verify.lean`.
