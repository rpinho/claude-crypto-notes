# RingCT balance and key-image linkability in Lean 4

**Verified with Lean 4.37.1.** The library uses only Lean and `Std`. All proofs are complete. The [verification log](results/verify.log) records the build, warning-as-error checks, axiom dependencies, and kernel replay.

## Balance

[Group.lean](RingCT/Group.lean) defines an additive group of points with generator `G` and scalar action by `Fin p`. The prime-order assumptions are `1 < p` and an inverse law for every nonzero residue. Generation is propositional. The theorem `Cyclic.generator_bijective` proves uniqueness as well as existence of scalar representations.

[Balance.lean](RingCT/Balance.lean) models inputs and outputs as lists of openings with natural amounts and modular masks. The fee is a natural number. Each commitment is `C(v,r) = v·H + r·G`. A separate transaction field, `rDiff`, holds a list of claimed mask differences. The balance predicate checks

```text
Σ C_in − Σ C_out − fee·H = (Σ rDiff)·G.
```

The list induction in `commitments_open` and group identities in `balance_iff` reduce this equation to

```text
Δv = Σ v_in − (Σ v_out + fee)             mod p
Δr = Σ rDiff − (Σ r_in − Σ r_out)         mod p
Δv·H = Δr·G.
```

| Theorem in `RingCT.Cyclic` | Result |
| --- | --- |
| `balance_binding_mod` | If balance holds and the totals differ modulo p, the explicit scalar `logWitness = inv(Δv) * Δr` satisfies `logWitness·G = H`. |
| `balance_binding` | The same conclusion follows from unequal natural totals when each total is below p, including the fee on the output side. |
| `conservation` | Under those bounds and balance, failure of this particular witness implies equality of the natural totals. |
| `exact_masks_iff` | When the claimed mask sum equals the actual difference, `H ≠ 0` and both totals are in range, balance is equivalent to exact conservation. |

The reduction uses the openings and claimed differences. It makes no assertion that a logarithm is mathematically nonexistent, or that an observer can read openings from commitments. It does not formalize computational hardness, range proofs, or an implementation of Monero.

## Double-spend detection

[Linkability.lean](RingCT/Linkability.lean) models the ring, message and image fields of a signature. `SignedBy` requires a nonzero secret, membership of `P = x·G` in the ring and image `I = x·H_p(P)`. These are premises about a correctly formed signature. The model omits the signature protocol and its verification proof.

* `Cyclic.double_spend_detection` gives equal images for the same secret across arbitrary rings and messages. It requires no hash injectivity. `Cyclic.same_public_key` derives the result from equal public keys.
* `reject_reuse` proves that after one successful registration, the ledger rejects the next use even after intervening insertions.
* `imageAt_point_injective` proves injectivity in the public point for fixed nonzero `x` and injective `H_p`. `imageAt_scalar_injective` proves injectivity in the scalar for a fixed point whose hash is nonzero.

**Global injectivity does not follow.** When the point varies with the secret, the injective identity hash and `G = 1` give `I(x) = x²` modulo seven. Distinct nonzero keys 1 and 6 both give image 1. Lean checks this in `Seven.injective_hash_is_insufficient`.

## Concrete checks

[Examples.lean](RingCT/Examples.lean) proves primality of 7 and instantiates the group on `Fin 7` with `G = 1` and `H = 3`.

| Example | Kernel-checked case |
| --- | --- |
| `honest_payment` | Inputs total 5, outputs total 4, fee 1. The claimed mask sum and actual mask difference both equal 3. |
| `binding_nonvacuous` | Inputs total 3, outputs plus fee total 5. The claimed mask sum is 4 and the actual difference is 3. Balance holds and the general theorem certifies witness 3. |
| `wraparound` | Inputs 6 and 6 total 12, equal to 5 modulo 7. Balance holds with exact masks and the candidate fails. Bounding individual amounts alone is insufficient. |
| `spend_nonvacuous` | Key 2 produces image 4 for two different rings and messages. The ledger accepts the first and rejects the second. |

## Reproduce

Run `./verify.sh --fresh` from the project root. The script writes `results/verify.log` and stops on failure. For a faster run, `./verify.sh` skips replay of the imported standard library and still rechecks all project modules.

[Audit.lean](Audit.lean) prints the axiom dependencies of the public results. It also checks all 158 project declarations, including generated and private declarations, against the allowlist of `propext`, `Classical.choice`, and `Quot.sound`. The audit imports Lean's inspection tools separately from the proof library.
