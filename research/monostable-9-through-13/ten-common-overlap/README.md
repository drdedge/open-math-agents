# Shared source weights on archived ten-face normal configurations

The archived planar and spatial examples admit each ordinary capped source representation separately. We retested every example whose blocker tree is one of the 46 open ten-face shapes. There are 39 planar examples and eleven spatial examples. **Fifteen configurations have entire neighborhoods excluded by physical row overlap.** For each of the other 35 configurations there is a single rational choice of all ten capped rows satisfying all 45 pair and 120 triple overlap constraints simultaneously.

| Geometry | Excluded control labels | Joint feasible | Excluded |
|---|---|---:|---:|
| Planar | 706, 707, 712, 713, 715, 716, 717, 718 | 31 | 8 |
| Spatial | 707, 712, 713, 715, 716, 717, 718 | 4 | 7 |

Both the pair bound and the triple bound separately certify each listed exclusion. The results apply to these normal configurations and their neighborhoods. They leave the corresponding tree shapes open. An admissible row system in the overlap relaxation need not arise at the volume centroid of an actual solid. [Source coordinates and ordinary relaxation](../ten-all-source/HIERARCHY.md) · [Three-source theorem](../ten-edge-covariance/COMMON-MASS.md)

## Exact certificate

Write aⱼ for the centered polar normals. Scale all coordinates by the reciprocal of the greatest absolute coordinate. For each source i the physical weights wᵢⱼ are nonnegative, vanish on i, sum to one, satisfy wᵢⱼ≤C=10/27, and give Σⱼ wᵢⱼaⱼ=−aᵢ/3. For a k-element source set S of size two or three, the common mass is the sum of the column minima. The common mass on every column of S itself vanishes. For each remaining column j take nonnegative rational αᵢⱼ with Σᵢ∈S αᵢⱼ≥1, and let all α vanish on columns of S. Then the common mass is at most Σᵢⱼ αᵢⱼwᵢⱼ.

For chosen scalars βᵢ and vectors dᵢ, use the row sum and barycenter equalities to bound this last sum by

    U = Σᵢ [βᵢ−dᵢ·aᵢ/3 + C Σⱼ≠ᵢ (αᵢⱼ−βᵢ−dᵢ·aⱼ)₊].

If every coordinate of every projected normal changes by at most ρ, the same calculation at the original coordinates adds at most (4ρ/3) Σᵢ ‖dᵢ‖₁ to U. Indeed the target source point moves by at most ρ/3 in each coordinate and a row-weighted mean moves by at most ρ. In the planar cases this also permits arbitrary components perpendicular to the two tested coordinates.

The checker takes ρ halfway between zero and the radius at which the upper bound meets the necessary physical minimum, 1/3 or 1/9 respectively. Across the 15 exclusions, **ρ=1/320000** works for every certificate of either size after the scale normalization. The larger case-specific radii and all strict comparisons use rational arithmetic. An ordinary linear program proposed the dual coefficients or feasible weights. The replay verifies the rational arrays directly. Feasible rows satisfy all barycenters exactly and have strictly positive margin on every nontrivial cap and tested overlap bound.

Run `python -IBS replay.py`. The replay identifies the complete input set from the existing tree list and coordinate files, then verifies both exclusions or the simultaneous witness for each configuration.
