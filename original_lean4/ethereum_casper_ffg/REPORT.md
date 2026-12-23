# Casper FFG accountable safety and plausible liveness

**Verified with Lean 4.37.1.** The project imports only Lean's standard library.
The [verification log](results/verify.log) contains the build, kernel replay,
the four principal theorem statements, and axiom reports for all 22 theorems.
There are no proof holes or custom axioms. Each principal result uses only
`propext`, `Classical.choice`, and `Quot.sound`.

| Result | Lean theorem | Conclusion |
| --- | --- | --- |
| Accountable safety | [`Casper.accountable_safety`](Casper/Safety.lean) | Conflicting finality implies at least one third of total stake is slashable. |
| Plausible liveness | [`Casper.plausible_liveness`](Casper/Liveness.lean) | Two honest rounds finalize a previously unjustified checkpoint at the next epoch. |
| Sharp safety bound | [`Casper.Example.tight_safety`](Casper/Witness.lean) | Conflicting finality occurs with exactly one of three equal stakes slashable. |
| Non-vacuity | [`Casper.Example.non_vacuity`](Casper/Witness.lean) | The other two validators meet the liveness hypotheses and can finalize at epoch 5. |

## Model and scope

[Model.lean](Casper/Model.lean) formalizes the fixed-validator protocol in
[Buterin and Griffith, *Casper the Friendly Finality Gadget*, §2](https://arxiv.org/pdf/1710.09437).
Each checkpoint is a path of natural-number child labels. Genesis is the empty
path, epoch is path length, and ancestry is the reflexive prefix relation.
Two checkpoints conflict when neither path is a prefix of the other.

A committee is a finite list of distinct validator identities with natural-number
weights and positive total stake. A history relates signers to source-target pairs.
Each signer contributes at most once to any stake calculation. The quorum check
`2 * total ≤ 3 * stake` is exact even when the total is indivisible by three.

A supermajority link requires a quorum signing the same pair from a strict ancestor
to a descendant. Genesis is justified and finalized. Justification propagates
inductively along links. A justified checkpoint with a link to a direct child is
finalized. A double vote consists of distinct pairs with equal target epochs,
including pairs that differ only in source. A surround vote has strictly nested
epochs `s₁ < s₂ < t₂ < t₁`. The slashable set includes either offense in either order.

The model treats signatures as attributed votes. Committee membership and balances
stay fixed. The path tree allows extending any selected fork through future epochs.
Liveness asserts existence of a cooperative schedule under that block availability
assumption. It gives no delivery deadline under censorship or network failure.
The model omits validator churn, rewards, penalties, fork-choice implementation,
and the additional finalization rules of deployed Ethereum clients.

## Why the results hold

### Safety

For quorums P and Q and any set S containing their intersection, induction on
the committee proves `stake(P) + stake(Q) ≤ total + stake(S)`. Applying the two
quorum inequalities gives `total ≤ 3 * stake(S)`. For a slashable pair of links
every common signer belongs to S, the set of all offenders.

Suppose less than one third is slashable. Two distinct justified checkpoints
at one epoch would have incoming links constituting a double vote for every
common signer. Thus justified checkpoints are unique per epoch. For a finalized
edge from epoch m to m+1, induction on a later justification chain shows it must
extend the finalized checkpoint. Meeting either endpoint epoch forces equality
by uniqueness. Jumping across both epochs would surround the finalized edge.
Ordering the two finalized checkpoints by epoch therefore rules out a conflict.
This proof requires no validity or honesty assumption on the history.

### Liveness

The hypotheses in [Liveness.lean](Casper/Liveness.lean) are explicit.

- `ValidState` bounds every recorded target by the current epoch. Honest signers
  are registered, have well-formed votes, and have no prior slashing offense.
- `Nondeadlocked` requires each past honest source epoch to be at most the
  epoch of some currently justified checkpoint. This sufficient historical
  condition follows if honest voters used justified sources, as proved by
  `nondeadlocked_of_justified_sources`. It makes no claim about future links.
- `Quorum` requires the cooperating honest signers to carry at least two thirds
  of total stake.

Positive total stake implies every link has a signer. The clock therefore bounds
justified epochs. Genesis supplies a base case, so a highest justified checkpoint
exists even if multiple forks tie. Extend its path to epoch `now + 1`, then append
one child at `now + 2`. The first round justifies the new checkpoint and the
second finalizes it. Each round adds exactly one vote per honest signer and
preserves all previous votes. Both resulting states remain valid and non-deadlocked.

Fresh target epochs exclude double votes and prevent an old vote from surrounding
a new one. The source epoch never decreases relative to the signer's earlier
votes, so the new vote cannot surround an old one. This last step explains why
a fresh target alone would be insufficient.

## Concrete witness

[Witness.lean](Casper/Witness.lean) uses three unit stakes and four links.
The two branches choose different first child labels.

| Branch | Epoch links | Signers | Finalized epoch |
| --- | --- | --- | --- |
| Left | 0 → 1 → 2 | Alice and Bob | 1 |
| Right | 0 → 3 → 4 | Bob and Carol | 3 |

Bob's 0 → 3 vote surrounds his 1 → 2 vote. The proof identifies Bob as the
only offender. Alice and Carol can cooperate from that same history to finalize
a new checkpoint at epoch 5 without either becoming slashable. The earlier
conflicting finalizations remain in the history.

## Reproduction

From the project directory, run `./verify.sh`. It records the toolchain versions,
runs `lake build`, replays the five modules with `lake env leanchecker -v Casper`,
and runs `lake env lean Verify.lean`. It scans the Lean sources for proof holes
and checks every printed axiom list against the allowlist. The transcript is
written to [results/verify.log](results/verify.log).
