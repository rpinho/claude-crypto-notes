# Binary FRI folding and Reed–Solomon proximity

**Verified in Lean 4.34.1.** All 53 theorems in [Fri.lean](Fri.lean) compile with warnings treated as errors. The [axiom audit](Audit.lean) found only `propext`, `Classical.choice` and `Quot.sound`. There are no proof placeholders or local axioms. The [verification log](results/verify.log) records source hashes, commands, timings and all 53 reports.

## What one round guarantees

Let the challenge be uniform over a field of size $q$. The input word is fixed before the challenge. Write $m$ for the number of distinct squares, so the original domain has $2m$ points. Distances in Lean are **counts of unequal symbols**. The probability statements below divide the verified counts by the size of the sample space. Query probabilities assume $m>0$.

| Experiment | Verified result | Lean theorem in `Fri` |
| --- | --- | --- |
| Compare a fixed pair of unequal input pairs | Exactly one challenge hides the difference if their slopes differ, zero otherwise | `card_bad_exact` |
| Compare two fixed words at a uniform challenge and an independent uniform squared point | Exactly $qV-S$ of $qm$ outcomes reject, where $V$ counts unequal pairs and $S$ counts those with unequal slopes | `query_count` |
| Count challenges hiding at least $k>0$ unequal pairs | At most $\lfloor S/k\rfloor$ challenges | `loss_count` |
| Allow any degree-$<d$ comparison polynomial after the challenge | If the input is more than $4t$ symbols from every degree-$<2d$ codeword, at most one challenge gives a fold within $t$ symbols of the smaller code | `proximity_bound` |

For the fixed-word experiment, the acceptance probability is
$1-V/m+S/(qm)$. Since $S\le V$, the rejection probability is at least
$(1-1/q)V/m$. If the input Hamming distance is $E$, then $E\le 2V$.
Thus a random fold preserves at least $(1-1/q)E/(2m)$ relative distance in expectation
(`query_bound`, `distance_bound`). All pairs use **one shared challenge**. The proof uses double counting and requires no independence between pairs.

The adaptive result follows from a separate reconstruction argument. Two distinct challenges with approximants $g,h$ of degree below $d$ determine the even and odd polynomials by interpolation in the challenge. Interleaving gives a polynomial of degree below $2d$. Every input mismatch lies over an output where at least one approximant disagrees. With $t,u$ output errors, the recovered polynomial has at most $2(t+u)$ input errors (`recover_distance`, `two_near_folds`). Taking $u=t$ gives the claimed $1/q$ bound on entering the smaller code's radius-$t$ neighborhood. In relative units the input threshold is $2t/m$ and the output radius is $t/m$.

## Algebra and domain

- `Domain.coset` constructs $cH$ for a unit $c$ and a finite subgroup $H$ of the units containing $-1$, with $2\ne0$. The proofs work on any finite negation-stable domain with $2x\ne0$ everywhere. `Domain.fiber`, `Domain.fiber_card` and `Domain.card_points` prove the two-to-one squaring property.
- `decompose` is a polynomial identity. The coefficients of $E,O$ are $f_{2i},f_{2i+1}$, and $f(X)=E(X^2)+XO(X^2)$. The fold is $E+\alpha O$. `fold_linear` proves linearity in the input. `degree_fold_lt` proves the strict bound $\deg f<2d\Rightarrow\deg(\mathrm{fold}_\alpha f)<d$ for every challenge, including $d=0$ with $\deg 0=-\infty$. Leading coefficients may cancel.
- `consistency` identifies the polynomial fold at $x^2$ with
  $[x(u+v)+\alpha(u-v)]/(2x)$ for $u=f(x)$ and $v=f(-x)$. `wordFold_sq` proves that the choice of square root gives the same answer for arbitrary words. `fold_codeword` connects the word and polynomial operations.

## Sharp example over ZMod 5

`Example5.D` is the full multiplicative group with four points and two squares. The cubic $X^3$ folds to $\alpha X$. At challenge one the degree drops from three to one, attaining the strict degree bound for $d=2$.

For the proximity test use $d=1$ and $t=0$. The cubic word disagrees with every affine polynomial somewhere. Its fold agrees with a constant everywhere exactly at challenge zero. Thus the exceptional set is $\{0\}$ and has probability $1/5$ (`far`, `sharp_proximity`). Against the zero word the same challenge hides both pairs together. Every other challenge detects both, giving eight rejections in ten outcomes (`sharp_pair`, `round_profile`, `sharp_query`).

## Reproduce

The project pins Mathlib commit `d13f23b723b8a846827a245b89c10fc7d3f11612`. This run used a local copy of cached dependencies. On a fresh checkout, fetch compiled dependencies with `lake exe cache get` first. From this directory run

```sh
python3 verify.py
```

The script runs `lake build`, rechecks the source directly with Lean, then checks every `#print axioms` result against the allowlist and writes `results/verify.log`. The recorded direct source check took 4.65 seconds with cached dependencies.

## Scope

These are single-round algebraic and counting results. A fixed-word collision bound alone does not control a comparison polynomial chosen after seeing the challenge. The adaptive bound above needs the stated distance margin. The development makes no end-to-end claim about a deployed Starknet verifier, commitments, Fiat–Shamir, or multi-round FRI composition.
