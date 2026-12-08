# Quadratic edge identity and ten-face support exclusions

Run `python -IB replay.py` in this directory. It uses only standard Python and the neighboring frozen ten-face proof packages. The mixed facet-moment certificates exclude canonical trees 113 and 324. Together with tree 112, this increases the ten-face census to 673 of 719 excluded, leaving 46 whole trees.

| Canonical tree | Prior inequivalent bottom-four orders | Remaining inequivalent orders | Direct support certificates |
|---:|---:|---:|:---|
| 113 | 28 | 0 | 6,7,8 |
| 114 | 46 | 13 | 6,9 |
| 324 | 24 | 0 | 8 |
| 431 | 6 | 6 | none |

For tree 113, the earlier ranked replay forces the least normal to belong to {6,7,8,9}. The new direct certificates exclude 6,7,8; its terminal-leaf symmetry also excludes 9. Tree 324 has no feasible order beginning with 7 or 8: the explicit support-8 dual and the two prefix duals 78 and 79 cover all such orders. All ten remaining canonical bottom-four orders begin with 97, 982 or 987. Two compressed quadratic certificates exclude 97 and 982. The full quadratic certificate excludes 987.

Labels at the same parent can be exchanged when both are leaves. On tree 113, exchanging 8 and 9 also excludes 9 as the least root projection. The checker replays the earlier ranked Gram certificates before reducing by these symmetries. When counting shorter-prefix and whole-support exclusions together, it skips every bottom-four order beginning with any certified prefix exactly once.

The first-order edge rows and augmented mixed facet moments have the derivations in ten-physical-roots and ten-mixed-orders. The augmented tests use first moments from sources 0,1,3,5 and second moments from 0,3. The additional quadratic edge tensor, cut fluxes and nine exact geometric controls are described in [EDGE-TENSOR.md](EDGE-TENSOR.md). The compressed model takes principal submatrices of the tensor Gram blocks on selected normal coordinates. Every stored certificate is verified by exact rational residual bounds and integer positive-definiteness tests.

For tree 431, the ranked scan has twelve labelled bottom-four orders, reduced to six by the terminal-leaf symmetry. The checker replays additional exact Gram duals on longer prefixes and enumerates every completion with the root last. Twenty-five full root projection orders remain. This count describes outer constraints on the normal Gram matrix and does not supply physical realizations.
