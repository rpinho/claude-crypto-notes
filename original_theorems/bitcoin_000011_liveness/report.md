# Post-ECC run existence in the Bitcoin upgrade model

**A paid execution exists in the worked protocol under both notice and replacement.** Lean proves that the party sends a PQC witness at height 2, that the transaction is mined with that witness at height 4, and that the payout is 1. The proof also preserves the upstream payout bound for **every** disabled run. See [the Lean module](BitcoinLiveness.lean) and [compiler output](BitcoinLiveness.log).

The result concerns existence in the idealized Appendix A model. It does not establish progress for every Bitcoin deployment, infinite throughput, or that every legal pre-upgrade history extends through the cutoff. No historical priority claim is made.

## What has to exist

An outline specifies events and transactions at each height, without mined witnesses. For fixed protocol, disabling policy, delay Δ and switch height b, `disabled_outline_iff` proves the following exact test for **any** outline. `disabled_exists_iff` existentially quantifies the outline.

| Requirement | Check on the outline |
|---|---|
| `Feasible` | The outline is consistent, required event preimages are available, and every mined transaction has at least one spendable witness meeting cutoff and preimage-learning rules. |
| `Fallback` | The party can make the usual witness at each call where the switching rule requires it. |
| `Relay` | Some held and rival schedules satisfy the original six `Nodes` rules with the sends determined by this outline. |

The three checks together are equivalent to the existence of a `Disabled` run with that outline. None assumes a legal or disabled run as input. The general test retains a schedule search. It covers mixed histories, including resends at the switch.

The proof exploits a dependency in `Spec/Cover.lean`. The outline fixes sends via `Switches`. The adversary's `Has` predicate then depends only on those sends and the outline. Changing mined witnesses while preserving block membership leaves `Has`, `Spends` and `Nodes` unchanged. The construction `realize` includes all eligible witnesses for each block entry, as permitted by the relational `Run.mined` field. Feasibility recovers the prescribed outline exactly. The reverse proof extracts all three checks from any disabled run.

This explains why a criterion using only backups of called transactions would fail. `Switches` permits a usual witness when a backup is unavailable. Conversely, a mandatory unrelated ECC-only transaction can make a block infeasible despite perfect backups on all calls, as in the earlier `CoverScope.lean` example.

## Eliminating the schedule search after ECC eviction

`Post` requires at least one call. Every call height e must satisfy all three inequalities.

- `b ≤ e` puts the call at or after the switch.
- `d.c + d.lag ≤ e` puts it at or after eviction.
- `d.c + d.valid < e` puts it strictly after the last ECC-valid block.

For these outlines, `Plan` adds exactly three checks.

1. The outline is `Feasible` as above.
2. At every call, the prescribed backup is PQC and the party can make it unaided at the call height.
3. Each called transaction is `Settled` by `e + Δ` on the proposed outline.

**Sufficiency.** `post_ecc_liveness_exists` constructs a disabled run with the exact outline and exhibits a post-expiry call, backup send and settlement. No global coverage, order or payout premise is needed. The construction holds each backup from its call onward, with no rivals. The earlier send supplies the items for `Nodes.origin`. Monotonicity of settlement discharges `Nodes.confirm` at every later start height. The model allows a held witness to remain after settlement.

**Necessity.** Under `Ordered`, `backup_run_iff` characterizes executions with backups available at every call. The proof of `forced_deadline` proceeds by induction on ancestors, using the upstream `Nodes.of_pqc` lemma after eviction. Under `Covered` and `Ordered`, `post_ecc_iff` characterizes all disabled runs on a given post-eviction outline. Globally, `post_ecc_protocol_iff` gives

```text
(∃ r, Disabled d Δ b r ∧ Post P d b r.outline) ↔ (∃ o, Plan P d Δ b o).
```

These equivalences specify the scope of minimality. A deadline on an outline can be checked without providing a run or node schedule. Finding such an outline may still be difficult. In the upstream definition a conflict with the transaction or an ancestor also counts as settlement. Actual transaction inclusion is proved separately in the example.

## Tightness and the executable example

The one-transaction family uses distinct owned signatures for the usual and backup witnesses. No signatures are given to the adversary. The call occurs at 2, the ECC cutoff is 1, validity grace is zero, eviction is at 2, and Δ is 2. Consistency requires eventual inclusion with no block containing this transaction before `3 + extra`. The payout is 1 exactly when inclusion occurs by 4. The theorem `Example.before` supplies a legal unswitched baseline for every parameter setting.

`Example.live_iff` proves for every natural delay and either replacement setting that a disabled run exists exactly when `available = true ∧ extra ≤ 1`. The executable Boolean function `Example.live` evaluates as follows.

| Backup available | Earliest block | Result | Proof |
|---|---:|---|---|
| Yes | 4 | true | `mined_and_paid` |
| No | 4 | false | `no_backup`, `backup_obstruction` |
| Yes | 5 | false | `no_relay`, `relay_obstruction` |

With no backup, the ordinary ECC send remains possible and an empty relay schedule satisfies the node rules. The mandatory block cannot contain a valid PQC spend because its owned signature was never available to send. With the backup restored and earliest block moved to 5, all block witnesses are feasible. The node rules force settlement by 4 and there are no conflicts. No relay schedule can satisfy that history. Both negative proofs exclude **all** disabled runs for their parameters. They keep the upstream node rules fixed. Weakening those rules themselves would only enlarge the set of runs.

## Safety composition

`SafeLive` pairs `Safe` with a paid execution of the specified outline, including the post-expiry call and PQC send. The three composition theorems invoke `Upgrade.Cover.notice`, `no_notice` and `replacement` from `Proof/Cover.lean`. These are exactly the proofs used by the public `cover_*` wrappers in `Solution.lean` lines 17–19. The notice and replacement cases are fully instantiated in `Example.notice_paid` and `Example.replacement_paid`. The no-notice result is parametric.

## Verification

Lean exited with code 0 and no warnings. All 42 theorem declarations have matching `#print axioms` reports. The combined dependency set is `propext`, `Classical.choice` and `Quot.sound`. There are zero `sorry` placeholders.

The module was compiled with Lean 4.34.1 and Mathlib revision `d13f23b723b8a846827a245b89c10fc7d3f11612`. The two upstream modules were compiled directly from checkout `a9d52cd52f439085d5bcb306a8c318cd258878e9` into a separate build directory. The upstream note remained clean. The log records input hashes, the command, evaluation, axiom reports and exit code.

To reproduce on this host, run from the results directory with the local pinned package cache.

```sh
source .env.sh
mkdir -p .build/Spec .build/Proof
lean -R "$L" -o "$B/Spec/Cover.olean" "$L/Spec/Cover.lean"
lean -R "$L" -o "$B/Proof/Cover.olean" "$L/Proof/Cover.lean"
lean -DautoImplicit=false -DrelaxedAutoImplicit=false -o .build/BitcoinLiveness.olean BitcoinLiveness.lean
```

In an independent checkout with the upstream modules built, run `lake env lean /absolute/path/to/BitcoinLiveness.lean` from the note's Lean project.
