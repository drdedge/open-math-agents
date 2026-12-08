# Central sections and root orders for the ten-face tree 142

Five four-label orders remain after the earlier tree-142 Gram certificates. The files in `inputs` give integer polar configurations for all five. The blocker tree, the order of the four lowest projections on the root, strict capped opposite-source conditions, affine rank three and exposure of every point are verified by `section_check.py`.

## Arbitrary heights over a specified section

Let K be a three-dimensional full-dimensional convex body with uniform volume centroid zero, and let E be a two-dimensional subspace through zero. Grünbaum's inequality for sections states that either closed half of K∩E cut by a line through zero occupies at least one quarter of its area. This is the case n=3, k=2 of the bound (k/(n+1))ᵏ.

The source is Sergii Myroshnychenko, Matthew Stephen and Ning Zhang, *Grünbaum’s inequality for sections* (the convex-body central-section inequality).

Write the three-dimensional normals in coordinates as (pᵢ,zᵢ), with inequalities (pᵢ,zᵢ)·x ≤ 1. The horizontal central section is the polygon Q given by pᵢ·q ≤ 1. Its shape is independent of all ten heights zᵢ; its full orthogonal projection may vary. A single direction w=(4,1) gives area(Q∩{w·q≥0}) < area(Q)/4 for 40 of the earlier 42 planar controls and the five new 142 controls. The exclusion concerns the proposed origin as volume centroid. It applies to all heights, including arbitrary correlated or independent perturbations. Any nonsingular simultaneous linear change of the two planar coordinates preserves these area fractions.

The checker constructs the polygon by all feasible pairwise halfplane intersections. Rational clipping and triangle areas give the half-area fraction f. For perturbations first divide all planar normals by their largest absolute coordinate. With R=max_{q∈Q}‖q‖₁, changing each planar coordinate by at most δ changes the gauge by at most δ‖q‖₁. Hence Q/(1+δR) ⊆ Q′ ⊆ Q/(1−δR) whenever δR<1. Its positive half-area fraction is at most f((1+δR)/(1−δR))². The reported radii make this strictly less than 1/4. The five new configurations have radii 1/256, 1/512, 1/512, 1/1024 and 1/512 in ascending prefix order.

Two earlier polygons, 431 and 432, and four alternative planar 142 controls in `widearea` pass the sectional inequality in every direction. To check this exactly, consider a rotating ray of angle θ and radial function r. The derivative of the area swept by the positive semicircle is (r(θ+π)²−r(θ)²)/2. In each open cell between vertex directions and their antipodes the two active halfplanes are fixed. A stationary interior direction is perpendicular to the sum of their normals; if that sum vanishes then the area is constant on the cell. Testing all cell endpoints and these stationary directions suffices. These alternate controls establish a limitation of the horizontal sectional test for four prefixes.

Run `python -IB section_check.py /path/to/monostable-9-through-13` for the section and projection checks. The directory argument may be omitted if this package is installed within that research directory.

## Complete root orders

The root is the final label in increasing root projection order because every nonroot normal has strictly smaller norm along its blocker path. There are 120 possible completions of each of the five prefixes before further tests. The 102 sparse integer Gram duals in `orders` leave 205 complete orders across those five prefixes. Each tested fifth or later label adds inequalities asserting that its root projection does not exceed any remaining projection. The four-label source-cap inequalities and the earlier conditional Gram rows apply throughout.

The `physical` files record edge-flux duals for extended prefixes. The verifier reuses the exact physical model and integer dual checker from `ten-physical-roots`. The 20 physical duals leave 4, 15, 15, 15 and 12 complete orders for prefixes 8796, 8973, 8976, 9873 and 9876 respectively. In total, 539 of the 600 complete orders are excluded. The fifth label must be 3 for both 8796 and 9876. Surviving complete orders have passed only the recorded exclusions.

Run `python -IB order_check.py /path/to/monostable-9-through-13` for the root-order tests.

## Actual uniform bodies and affine metrics

Intersect the ten halfspaces with right-hand side one for each file in `inputs`. The affine replay independently integrates each solid and recomputes its volume centroid. For every designated unique stable facet, its branch certificate enumerates edge-neighbor blockers, ending in strict linear dependencies or directed blocker cycles. An integer invertible metric factor attains two stable faces for each body. Thus the minimum over its nondegenerate invertible affine images is exactly two.

The neighborhood replay also checks strict signs of all seven maximal minors in the terminal circuits and preserves every four-point orientation. Its reported centered and arbitrary-input radii use the reference normalization of `ten-affine-neighborhoods`: the maximal-determinant normal basis, the true volume centroid, and then common scaling to maximum coordinate one. These are different reference coordinates from the planar-coordinate sectional radius test. Run `python -IB affine_check.py /path/to/monostable-9-through-13`.

The mixed second-moment replay in [mixed](mixed/README.md) leaves 35 of the 61 complete orders from the first-order physical replay. Across the original 600 orders, 565 are now excluded. The [supported-ray replay](support/README.md) restricts the possible facets hit by the ray in direction −a₈ for prefixes 8796 and 9876.

The subsequent [supported-ray covariance replay](ray-covariance/README.md) excludes all 12 remaining orders under prefix 8973. Tree 142 has 23 unresolved complete orders, 12 under 8976 and 11 under 9876. Across the original 600, 577 are excluded.

The supplementary [remaining-order replay](remaining-orders/README.md) leaves 16 complete root orders, 8 under 8976 and 8 under 9876.

The [mixed-moment wall bound](wall-moments/README.md) further requires Cov(s₀,s₄)>9/25 on both surviving five-prefixes.
