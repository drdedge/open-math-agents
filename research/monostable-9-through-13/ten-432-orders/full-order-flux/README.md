# Full projection orders on ten-face tree 432

The [earlier classification](../README.md) leaves thirteen possible four-label prefixes. Each has five remaining nonroot labels and fixes the root last, giving 1,560 candidate complete orders. The new search excludes 1,468 with 157 integer Gram dual certificates. There are 92 remaining complete orders across all thirteen prefixes. The [manifest](remaining.json) lists them explicitly.

A prefix orders the scalar products a₀·aᵢ from smallest to largest. Each additional digit supplies comparisons to every unplaced label. Ties are included. The dual combines these rows with the existing capped polar moment, ancestor and root support inequalities. Negative definiteness is checked with integer arithmetic. From this directory run `python -IB replay.py` to reconstruct the candidate set and verify every exclusion. The four-label prerequisite has its own replay one directory above.

## Physical refinement

For each prefix 984371, 98472, 98473651, 984762, the additional dual uses the three slack sources at facets 0, 4 and 9, the shared cone masses, supported points and ranked edge fluxes. These certificates exclude a further 10 orders. The [physical survivor list](physical-remaining.json) contains the remaining 82 full orders. Run the same replay to verify both stages.

## Rational relaxation witnesses and a covariance restriction

The orders 4893726150 and 9847362510 satisfy the three-source physical edge-flux relaxation exactly. Their stored integer points satisfy every scalar row and all positive-definite matrix tests. For order 4893726150 a separate integer point satisfies the physical edge-flux model with all ten source rows simultaneously. The replay checks all ten positions of both complete orders, including the root last. These moment points have positive definite 10-by-10 normal Grams. A three-dimensional physical realization would require rank at most three.

For each of the eight prefixes beginning in 4 or 8, the first label has depth four. Therefore d=maxᵢ(−a₀·aᵢ)/|a₀|² < 34657/100000. Even the depth-five facet 9 has projection at most d. Only facets 4, 8 and 9 exceed depth three, so every other negative projection is at most 1/4 in units of |a₀|². These are exactly the hypotheses of the [three-facet mass allocation and two-wall covariance argument](../../ten-431-grouped-facets/README.md). In that argument the group {8,9} may be any pair from {4,8,9}, with the larger projection put first in the estimate. Thus every pair in this triple has variance of its normal difference greater than 157/400 for the uniform solid in support-one normalization. Integer Gram certificates give Euclidean squared-distance bounds specifically on a₈−a₉. Comparing this Rayleigh quotient with the root-normal variance bound 3/5 yields the values in [CONDITION.txt](CONDITION.txt). Run `python -IB condition.py` to verify these eight conditions.
