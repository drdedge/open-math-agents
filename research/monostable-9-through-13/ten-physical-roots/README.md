# Physical facet masses on the 49 remaining ten-face trees

Run `python -IB replay.py` from this directory with standard Python 3. No solver is needed. Ranked physical and edge constraints together leave eight of the earlier 70 bottom-four orders on tree 112. All 49 checkpoint trees still have unresolved orders. The 49 parent arrays are copied from the research checkpoint. Numbering is the canonical numbering in ten-gram-supports/targets.json. REPLAY.txt records the result.

| Tree | Excluded negative root supports | Relation to earlier results |
|---|---|---|
| 112 | 6, 9 | The earlier ranked calculation leaves 70 bottom-four projection orders. These two exclusions close 10 and 18 of them respectively. This leaves 42 before the ranked edge constraints below. |
| 142 | 7 | The five previously unresolved four-label orders all begin with 8 or 9, so this exclusion overlaps the earlier ranked replay. |
| 216 | 6, 9 | Independent earlier lifted certificates cover both supports. |

This gives five distinct support exclusions on three of the 49 trees. Two support labels advance the prior ranked and lifted coverage summarized here. None of the 49 trees is fully excluded. Positive Gram relaxations and fixed-coordinate controls below contribute zero to these counts. Tree 480 serves as a complete replay control outside the 49.

For each tree the selected support j minimizes a₀·aⱼ. The root has maximum normal length and its squared norm is the normalization. The forced projection bound a₀·aⱼ≤−1/3 excludes nodes at depth at most three by the cosine-product path estimate. Identical marked rooted trees give equivalent supports. Ordered leaves additionally rank the next three smallest root projections, and ties permit every consistent order.

## Physical Gram model

Write Hₖ for the volume fraction of the pyramid from the volume centroid to facet k, bₖ for that facet’s area centroid and μₕₖ=Hₖ(1−aₕ·bₖ). Both H and every source row μₕ have total one. The identities ∑Hₖaₖ=0 and 3∑μₕₖaₖ=−aₕ follow by divergence. The inequalities Hₖ≤1/4, μₕₖ≤10/27 and μₕₖ≤4Hₖ follow from the cone bound, first moment face cap and centroid asymmetry. The included derivations give the normalization and the face cap proof.

Each nonnegative mass and its cap complement multiply the same normal Gram matrix X. The resulting matrices are positive semidefinite and satisfy the same homogeneous blocker, predecessor and path projection constraints as X. A certified ray w of support D=w·aₖ>0 hits facet k at w/D. The planar centroid inequality then gives

    Hₖ(D−w·aₕ) ≤ 3μₕₖD ≤ Hₖ(9D−w·aₕ).

These rows use the same mass-scaled Gram entries as the divergence constraints. model/focused.py and model/adaptive.py specify the relaxation and source selection. The dual checker in model/cov.py uses only integer or rational arithmetic. Each matrix multiplier is checked positive definite by fraction-free elimination. After bounding every remaining scalar residual by the magnitude allowance X₀₀, the base Gram coefficient must be strictly negative definite. Independent repeated certificates of the same branch are omitted from the archive.

## Feasible relaxation and fixed controls

For tree 431, negative root support 4, an integer Gram matrix and rationally scaled facet masses satisfy the relaxed model selecting sources 0, 1 and 2. The verifier checks every equality, inequality and positive semidefinite block. The main Gram is positive definite of order ten. This evidence establishes a barrier to that particular convex relaxation. A physical polyhedron would also require a Gram matrix of rank at most three and actual shared scalar-matrix products.

The 28 fixed normal fixtures all correspond to shapes in the 49. Seventeen contradictions use the two root rays, the planar projections of the divergence equations and the physical mass caps. They also rule out extensions of those fixed projected normals when the projection plane contains the root normal. Eleven more use affine dependence of the displayed normals, and apply to the full specified normal vectors. The files in ten-physical-mass/strict contain the input coordinates. No fixed-vector exclusion rules out other coordinates of the corresponding tree.

The master replay also verifies the original ranked duals for 112 and 142, and the two earlier interval-lift duals for 216. All decisions in the counts therefore replay without a numerical search.

## Ranked edge constraints on tree 112

The earlier 42 residual orders are further reduced to 8. The 26 non-overlapping prefixes in prefixes.json cover 34 of them. The full replay checks each integral dual and reevaluates the earlier ranked and support certificates. Tree 142 still has five unresolved ranked orders.

For a lower prefix S of axial projections xᵢ=a₀·aᵢ, let D equal the sum over i in S of (Hᵢ−3μₕᵢ)xᵢ−Hᵢxₕ, with normalized cone fractions H. The facetwise edge identity in derivations/edge-identity.md expresses D as the sum of nonnegative outward fluxes. Applying the identity to the complementary slack 4−sₕ gives the upper bound D≤−8Σᵢ∈S Hᵢxᵢ. The trace of the edge tensor also gives 3Σ μₕᵢXᵢᵢ≥Σ HᵢXᵢᵢ. Both families hold directly in the physical Gram blocks. The certificates impose the ranked projection comparisons and select the source labels specified in their filenames. Individual row contributions need not be essential to a certificate.
