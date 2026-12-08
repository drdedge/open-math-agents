# How close two horizontal directions must be

Suppose a homogeneous monostable thirteen-face polyhedron has half-turn symmetry and exactly three distinct unoriented horizontal normal directions. Write their unit representatives as u₁, u₂, u₃. At least one pair satisfies |uᵢ·uⱼ| > 3/4. Its acute separation is therefore less than arccos(3/4), about 41.41°. Unless the first four side orbits share one direction and the last two each have their own, the stronger threshold is 4/5, or about 36.87°. In particular no assignment of the six side orbits to three equiangular directions is possible. The geometric reduction to a six-link path and its axial range 0.349 < d < 0.481 are prerequisites. [Six-link reduction](../six-chain/README.md) · [Upper end of the axial range](../phase-band/README.md)

## Consecutive angles bound the support

Let αᵢ be the colatitude of the representative of orbit i in the blocker path, starting at the positively oriented unit axial normal. Let θ be the angle between two consecutive representatives at colatitudes α and β. If the absolute dot product of their horizontal unit directions is at most C, then

    cos θ ≤ cos(α−β) − (1−C) sin α sin β.

For identical directions use C=1. The product of the positive cosines along the six-link path and its last link to the downward vertical bounds d from above. A quarter-degree partition of [0,π] bounds the first and last factors and every transition. For each next colatitude bin, take the maximum of the previous products multiplied by the relevant transition bound. The resulting upper bound depends only on the five indicators of a change in horizontal direction. Every multiplication of an upper bound rounds up. A nonpositive transition cannot represent an acute blocker angle and contributes zero.

There are 90 partitions of the six side orbits into three nonempty classes. Earlier angle-independent proofs cover 46. The path bound with C=4/5 covers another 37. For the remaining seven, the same computation on two-degree colatitude bins within the current candidate box bounds each prefix and suffix product. If these bounds for orbit i are U and V, its length nᵢ obeys d/V ≤ nᵢ ≤ U. Intersect these bounds with those from the [inclination checker](../two-directions/README.md). Six of the seven partitions close at C=4/5. The partition with classes {1,2,3,4}, {5}, {6} closes at C=3/4.

## The narrowest of two strips

At each height let X, Y and Z be the halfwidths in the three directions, with each halfwidth the minimum over its group. Let δ₁, δ₂, δ₃ be the absolute determinants of the other two horizontal unit normals, normalized by the largest of these three numbers. All are at least r for any 0 < r ≤ √(1−C²). In coordinates scaled by these determinants, section area is a positive, height-independent constant times F(δ₁X,δ₂Y,δ₃Z). For a ≤ b ≤ c the symmetric function is

    F(a,b,c) = 4ab − max(0,a+b−c)².

This is the area of a centered rectangle cut by a diagonal strip. The coordinate change, the symmetry in the arguments, and the formula are derived in the [three-strip area calculation](../three-strip-area/README.md).

Designate any width as the first argument a, regardless of its size, and set m equal to the smaller of the other two scaled widths. Then

    4am − a² ≤ F ≤ 4am.

The parallelogram from the designated strip and the narrower other strip gives the upper bound. Monotonicity gives F ≥ F(a,m,m). This last value is 4am−a² when a ≤ 2m and 4m² otherwise, proving the lower bound in both cases.

Let y and t be a negative and a positive height. Suppose Lᵢ bounds Wᵢ(y)/Wᵢ(t) from below in group i. For the designated group i, suppose B bounds Wᵢ(y) from above and b bounds both other widths at y from below. The negative-to-positive section area ratio is at least

    max(0,1−B/(4rb)) Lᵢ min(Lⱼ,Lₖ),      b>0.

Indeed a(y)/a(t) ≥ Lᵢ, m(y)/m(t) ≥ min(Lⱼ,Lₖ), and a(y)/(4m(y)) ≤ B/(4rb). This estimate keeps its dependence on the designated width even when the other two strips are arbitrarily wide. The upper negative-side width uses (1/nᵢ + s cos αᵢ/d)/sin αᵢ at height y=−s/d. An unavailable bound disables that comparison. The checker also uses the two smallest group ratios, and r² times the area ratio obtained from the unscaled widths. The latter follows by monotonicity and quadratic homogeneity of F. Each estimate compares the same two physical sections.

The program integrates the best rigorous pointwise ratio over 64 slabs on each side, using the [axial moment formula](../two-directions/README.md). A negative-side moment strictly larger than the positive-side moment contradicts the homogeneous centroid at zero. A box with no feasible inclination is discarded. Otherwise every child interval is checked until a strict contradiction is certified.

## Replay

Run `python -IB replay.py` with NumPy and a C++17 compiler. An optional integer worker count parallelizes distinct partitions. The driver checks the earlier angle-independent cases, reconstructs all path bounds, and revisits every subdivision of all seven remaining assignments. The quarter-degree trigonometric table has rational enclosures. Fixed-point interval and path computations use directed integer rounding. [Replay output](REPLAY.txt)
