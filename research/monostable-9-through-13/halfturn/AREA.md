# Comparing the areas of two horizontal sections

This proof uses the half-turn about the vertical axis. Normalize the unique stable root to z=1 and write the paired side inequalities as |u_i·x| ≤ 1−b_i z for horizontal x. Write −d and −e for the smallest two b_i, counting each orbit once. At least one b_i is negative, since the solid is bounded. The horizontal sections S(z) are centrally symmetric with common center on the axis. Their area A(z) is positive between −1/d and 1. The unique minimizing orbit for the remaining eleven-face path has depth five, as shown in the [fork and path replay](fork/README.md).

## Single-strip expansion and the two largest rates

Inside a fixed centrally symmetric planar convex set, increasing the half-width of a centered strip by a factor k≥1 increases intersection area by at most a factor k. Integrate chord length perpendicular to the strip boundary coordinate. Those chords have an even concave length as a function of displacement from the central line, so their average over the enlarged interval can only decrease. The argument includes a strip as ambient set when the other strips alone form an unbounded intersection: the relevant chords are finite, or equivalently one can first truncate by a large centered square.

Between heights y<z every strip half-width gains a factor (1−b_i z)/(1−b_i y). This ratio is decreasing in b_i. Set g₁=(1+dz)/(1+dy) and g₂=(1+ez)/(1+ey). Scale S(y) by g₂. The nonminimizing strips at z are at most this wide, and the fastest strip widens by at most g₁/g₂ after this scaling. The single-strip result gives A(z)≤g₁g₂ A(y). In particular the ratio A(z)/[(1+dz)(1+ez)] is nonincreasing. Comparing A(z) to A(0) on both sides of zero and integrating the axial moments yields

    (2d−e)/(12d³) ≤ 1/2+(d+e)/3+de/4,
    e ≥ 2d(1−2d)/(1−2d+3d²).

The first expression on the left is the integral of t(1−dt)(1−et) on [0,1/d]. The homogeneous centroid requires zero axial moment. The last lower bound for e decreases on [1/3,27/64], since the derivative has the sign of 1−4d+d².

## Small d

If d≤7/20, the preceding formula gives e≥28/89>1/4. Every orbit up to depth three has b_i≥−1/4 by the angular path bound. Thus the fourth orbit has b₄=−e, while the fifth has b₅=−d. The angle chain ending at the fourth orbit has four inclination differences and a closing angle to the downward axis whose cosine product is at least 28/89. Each angle lies between 15° and 55° by the one-angle Jensen bound checked in lower-band/replay.py. A negative increment is impossible because the other four angles would give a product of at most 1/4.

The integer box check in lower-band/check.cpp uses the sibling diameter-ball and end-height estimates from fork/README.md with fifth b₅≥−7/20. The upper initial reciprocal length is 89/28 instead of 3. Write Y₀ for the positive y-intercept of S(0) in coordinates with first strip normal along x. Its per-box negative area bound divided by 2Y₀ is r(t)(1−dt) and the positive area bound in the same units is 2r₁(t)(1+dt). Here r(t) is a certified disk radius at −t and r₁(t) bounds the first strip radius above. The integer code substitutes the weaker upper bound 7/20 for d and clips negative lower bounds to zero.

For boxes not already ruled out by these bounds let x=A(0)/(2Y₀). The disk-and-central-chord diamond at height zero gives x≥r(0), and the rectangle from the first strip gives x≤2r₁(0). The verifier encloses x in 16 successive closed subintervals and uses the two-largest-rates bounds in each. Replace the negative lower area bound by its maximum with x(1−dt)(1−et) when both factors are positive, and the positive upper area bound by its minimum with x(1+dt)(1+et). For e the checker uses the smaller of 7/20 and the upper bound furnished by the fourth normal together with the 1/4 bound for earlier normals. Every height slab of width 1/40 uses outward integer estimates. Positive moment strictly smaller than absolute negative moment in every subinterval rules out the angle box. The complete replay has 319,618 leaves.

## Large d

Suppose d≥7/20. Follow the five successive blockers from the axial root to the minimum orbit. Write θ_i for inclination and n_i for length. Use the five successive differences of inclination and the closing angle π−θ₅. They sum to π, and multiplying their cosines bounds d above. Each angle is positive because, with a nonpositive angle, the other five have sum at least π and their cosine product is bounded by cos(π/5)⁵<7/20. Each is at most 65° because, with one angle a fixed, the product is at most cos(a)cos((π−a)/5)⁵, decreasing for a≥π/6. At 65° the verifier checks a strict upper bound below 7/20. Jensen also gives d≤cos(π/6)⁶=27/64.

A cut strengthens the area-ratio test at positive heights. If a centrally symmetric planar polygon contains a centered disk of radius R, the fraction of its area in any strip of half-width w is at most C(w/R), where C(x)=1−(1−min(x,1))² for x≥0. In each half of the polygon, dilate towards a supporting point furthest from the central line. At least the fraction (1−w/W)² of the half lies beyond the strip when w<W, where W≥R is the actual directional half-width. Take both halves.

For y<0<t, let R be a disk radius in S(y) and W the half-width at t of any nonminimizing strip. Scale by g₂ and impose this particular strip before expanding the fastest strip. The cut estimate bounds the retained fraction of the scaled S(y). Expanding the fastest strip, keeping this cut fixed, still gains area by at most g₁/g₂. All other strips at t are included in the scaled ones. Thus

    A(t)/A(y) ≤ g₁ g₂ C(W/(g₂R)).

Put y=−s/d, with 0<s<1. Write P=∫₀¹ t A(t) dt, which is positive. Define B(s,t)=g₂ C(W/(g₂R)). The ratio inequality gives P ≤ A(y)/(1−s) times ∫₀¹ t(1+dt) B(s,t)dt. Since the absolute negative moment equals P, cancel P to obtain the necessary inequality

    ∫₀¹ s(1−s) / [∫₀¹ t(1+dt) B(s,t)dt] ds ≤ d².

## Checking the inequality over every path

Run slice-comparison/replay.py. Its five outer intervals partition the range of the first angle. Each node contains six angle intervals and a d interval. The sum contracts the angle box, and the cosine product bounds d from above. For orbit i, the prefix product bounds n_i above and the suffix product after i divided by the lower bound for d bounds 1/n_i above. These give outward strip width bounds. In particular R can be the minimum over all five strips of a lower bound for (1/n_i+(s/d)cosθ_i)/sinθ_i. At the minimum orbit its exact axial slack is 1−s; at other orbits it is at least 1−(e/d)s. The verifier uses the stronger of the two available bounds on every strip. For W it takes an upper bound for the minimum of the first four strip widths at the positive height. Only the fifth orbit is omitted from this upper width.

The slow growth factor g₂ is bounded above on each negative slab using the upper e and lower d. The perspective g C(v/g) is nondecreasing in both g and v≥0. For v<g it is 2v−v²/g; for v≥g it equals g. It is jointly concave, being the infimum over 0≤k≤1 of the affine forms 2(1−k)v+k²g. With a fixed negative band and R lower bound, the positive upper W is a minimum of affine functions of t, and the upper g is affine in t. Their perspective therefore gives a concave upper bound for B. Jensen bounds its weighted mean on every positive slab by evaluation at the mean t for weight t(1+d_hi t), which the verifier computes with integer polynomials. The exact negative slab weight is the integral of s(1−s); a slab with insufficient bounds may contribute zero. Strictly exceeding the upper d² rules out the node. The integer cover returned no unresolved nodes.

The scale for directions, lengths, and products is 10⁶. Every quotient rounded up uses a nonnegative integer ceiling, and fl rounds signed quotients downward. The cutoff v²/g uses a 128-bit integer square. For the finite sentinels, if both v and g lack useful bounds the slab contributes exactly zero after downward rounding. The cap on a lower disk radius is conservative. Upper strip radii are at most a few billion scale units even at the smallest positive grid sine, and g is at most 2×10¹² when the denominator is a positive scaled integer. The largest intermediate product in a positive weight times a finite bound is below 4.1×10¹⁸. All other signed products fit in 64 bits. The checker uses integer arithmetic throughout.
