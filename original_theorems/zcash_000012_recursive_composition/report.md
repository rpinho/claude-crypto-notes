# Depth-bounded extraction for a shielded Zcash chain

[Lean module](ZcashRecursiveComposition.lean) · [Compiler and axiom log](ZcashRecursiveComposition.log) · [Machine-readable summary](summary.json)

**Result.** Given a one-step extractor that remains applicable to its own predecessor producers, Lean proves that the probability of accepting a depth-`d` chain and failing to extract a complete history is at most `d × eps_step`. The proof also bounds the total work, including any reruns of earlier producers. Both bounds apply to one ranked IVC chain.

**Scope.** This is a conditional composition theorem. Assumption A3 in [SOUNDNESS.md](../../../repo/notes/000012-pq-zcash/SOUNDNESS.md#assumptions) remains open for the concrete recursive design. A deployment would need to instantiate the one-step contract below, prove that its verifier and ledger implement the model, and establish a depth bound. The result assigns no post-quantum security level to Zcash.

## What is extracted

The standalone module imports only `Std`. The following correspondences describe its abstraction of the source files. There is no dependency on a build of the note.

| Source definition | Counterpart in the module |
| --- | --- |
| [LedgerRules/RecursiveNode.lean](../../../repo/notes/000012-pq-zcash/lean/shared/recursive-ledger/LedgerRules/RecursiveNode.lean) defines `St`, `Blk`, `genesis` and `apply` | `Ledger` supplies the pruned state, public block, initial state and a partial block transition. A link must reproduce the claimed successor state and extend its predecessor's exact block list by one block. |
| [LedgerRules/Facts.lean](../../../repo/notes/000012-pq-zcash/lean/shared/recursive-ledger/LedgerRules/Facts.lean) defines `V` and `S`. The recursive node builds `Body.facts` and checks `R`. | `Evidence.valid` matches ordered value and spend-authority facts to the block, including repeated occurrences, and checks a witness for each. The specific circuit, signature, history and anchor checks belong in the supplied relations. |
| [Statement/KeyedStatement.lean](../../../repo/notes/000012-pq-zcash/lean/systems/recursive-design-theorem/Statement/KeyedStatement.lean) defines `Ext` and `Owed` | `PCD.History` requires a verified predecessor and a valid link at every positive rank, ending at verified genesis. This specializes the obligation to one predecessor per transition. |
| [LedgerRules/SafeNode.lean](../../../repo/notes/000012-pq-zcash/lean/shared/recursive-ledger/LedgerRules/SafeNode.lean) states ledger safety given witnesses | `ledger_transfer` gives the same probability bound for an accepted violation of any property established separately on complete histories. Such a property can include a collision exception. |

A claim carries the public blocks newest first, the tip and certificate bytes. The verifier checks rank against the block count and checks genesis directly at rank zero. `PCD.extract` returns a list of links, each containing a predecessor claim, block and evidence. It runs a fixed schedule for all `d` levels. A missing opening leaves a short result. The separate inductive specification `History` requires exactly `d` links, as proved by `history_length`.

## Hypotheses and proof

The finite experiment draws an index from a nonempty list of worlds. Repeated entries encode rational weights. Each world can contain shared oracle data and all random tapes. The error is the **joint probability** of acceptance and extraction failure. A conditional failure rate among accepted inputs would additionally depend on the probability of acceptance.

For each admissible producer at rank `k + 1`, `StepLaw` requires the following.

1. The producer obtained by `peel k` is admissible at rank `k`. Its output in the same world is the predecessor carried in the link.
2. The probability of acceptance together with a missing or invalid opening or a rejected predecessor is at most `eps_step`, with `0 ≤ eps_step ≤ 1`.
3. If the current producer costs `T`, the step charges extra work `W ≤ rT + c`, and the predecessor producer costs at most `T + W`. Here `r` counts additional replays and `c` covers local work including output. Both inequalities hold on every world.

The error hypothesis must hold over all the resulting producers, including the auxiliary information and resources they acquire. A bound only for the original prover is insufficient. The note's [validator statement](../../../repo/notes/000012-pq-zcash/lean/systems/recursive-design-theorem/Statement/KeyedStatement.lean) explains why its ideal-cipher step does not supply this hypothesis for circuits that compute BLAKE3. The module also leaves the actual cost of each extraction operation as an implementation obligation.

`PCD.split_failure` proves pointwise that a failed history after acceptance implies either local failure or failure on the extracted predecessor. Counting this union in the original experiment and inducting on rank gives the probability bound without independence. The cost proof carries forward a bound on work already spent. Each step increases it from `B` to at most `(1 + r)B + c`, which also covers the next producer.

## Bounds and parameter choice

For initial production cost `T₀` and `a = 1 + r`, [recursive_extraction_soundness](ZcashRecursiveComposition.lean#L281) proves both inequalities.

- **Error** is at most `d × eps_step`.
- **Total work**, including root production, is at most `a^d × T₀ + c × (1 + a + … + a^(d−1))`. The sum is empty for depth zero. With zero replays this becomes `T₀ + d × c`. With one additional replay per step it becomes `2^d × T₀ + (2^d − 1) × c`.

For a nonnegative target and **positive depth**, [sufficient_depth_security](ZcashRecursiveComposition.lean#L300) applies whenever **`eps_step ≤ eps_target / d`**. At depth zero the joint error is zero. For instance, at depth 1,024 a target of 2⁻¹²⁸ calls for a per-step bound of at most 2⁻¹³⁸. This example illustrates a budget and makes no claim about achieved parameters.

`depth_budget_iff` proves the threshold is exact for the linear bound. Individual systems may have overlapping failure events and smaller total loss. [Sharpness.tight_example](ZcashRecursiveComposition.lean#L456) proves that the coefficient cannot generally be reduced. In a toy counter ledger with `n > 0` equally likely worlds, world `w` omits exactly the opening at rank `w + 1`. The local error is at most `1/n`, all roots are accepted, and the joint failure probability is exactly `d/n` for every `d ≤ n`.

Depth here counts extraction calls on a single chain. A branching merge would need a bound on the number or cost of all required child openings, or a separate batch extraction theorem. Unranked termination, collision probabilities and the concrete ledger's remaining safety premises are outside this result.

## Verification

Lean 4.34.1, pinned by the source note, compiled the module with warnings treated as errors and exited successfully. The log records the source digest, the two theorem signatures, and `#print axioms` for all 15 public theorems. All dependencies lie in `propext`, `Classical.choice` and `Quot.sound`. The scan found zero `sorry` or `admit` occurrences. The temporary compiled object was used only for verification.

To reproduce the kernel check and axiom output from this directory, run

```sh
lean +leanprover/lean4:v4.34.1 -DwarningAsError=true ZcashRecursiveComposition.lean
```
