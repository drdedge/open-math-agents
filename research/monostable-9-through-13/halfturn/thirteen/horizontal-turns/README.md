# How often horizontal normals can turn on the six-link path

On the [remaining thirteen-face half-turn path](../six-chain/README.md), take the acute angle between the unoriented horizontal normals for each pair of consecutive side orbits. There are five such angles. Let θ₁ ≥ θ₂ ≥ θ₃ ≥ θ₄ ≥ θ₅ denote the angles sorted by size. The following necessary conditions apply for any number of distinct horizontal directions.

| Quantity | Strict upper bound |
|---|---|
| Second-largest angle θ₂ | arccos(4/25) |
| Third-largest angle θ₃ | arccos(151/200) |
| Fourth-largest angle θ₄ | arccos(43/50) |
| Smallest angle θ₅ | arccos(907/1000) |
| Angle from orbit 3 to orbit 4 | arccos(147/200) |

In particular, two separate changes of 81° or more are impossible, and some consecutive pair makes an angle below 25°.

## Exclusion of equally spaced directions

If the six side orbits use m distinct directions, at least m−1 of the five consecutive steps change direction. If every distinct pair were separated by at least β, those m−1 turns would all be at least β. Thus for m=4, 5 and 6 the smallest separation between distinct directions is strictly below arccos(151/200), arccos(43/50) and arccos(907/1000), respectively. These bounds are strictly smaller than 45°, 36° and 30°. The exact grid replay compares the relevant cosines. The [three-direction proof](../separated-directions/README.md) gives a smallest separation below arccos(3/4) when m=3, and [the two-direction exclusion](../two-directions/README.md) gives m≥3. Consequently no candidate has an equally spaced set of distinct unoriented horizontal directions, for any possible m.

## Bounding a product on a continuous domain

The side normals on the blocker path have colatitudes α₁ through α₆. The path starts at the upward axial normal (α₀=0) and ends at the downward axis (α₇=π). Let d be the magnitude of the lowest axial component, with the stable plane at height 1. Successive blocker inequalities bound d from above by the product of the cosines of the seven consecutive spherical angles. These cosines are positive for a feasible path.

Mark any of the five interior links where the absolute horizontal cosine is assumed to be at most C. The ordinary spherical cosine formula bounds that link by the positive part of

    D(a,b) = cos(a)cos(b) + C sin(a)sin(b).

At unmarked links use C=1. The two end factors are the positive parts of cos(α₁) and −cos(α₆). Denote the resulting product by f. The exact axial bound d>349/1000 makes any flagged pattern impossible if the supremum of f is smaller.

We bound f on a quarter-degree grid and control its value between grid points. Fix five coordinates and vary x, the remaining colatitude. Only two factors depend on x. Each unclipped factor g is sinusoidal, with g″=−g and |g|, |g′|≤1. On intervals where both are positive their product therefore has second derivative at least −4, including the constant product of the remaining factors in [0,1]. Where at least one is strictly negative the clipped product is zero. At an activation or deactivation boundary the derivative jumps upward or stays continuous: one side has derivative zero and the adjoining nonnegative function meets zero there. A simultaneous zero of both factors has zero derivative. Thus f(x)+2x² is convex on the full interval. Linear interpolation across a grid interval of length h bounds f above by the interpolation of the two grid values plus at most h²/2. Interpolating successively in six coordinates bounds f above by its largest grid value plus 3h². Here 3(π/720)² < 58/1,000,000.

For each mask of flagged links the replay maximizes over the grid by propagating the largest running product at every node to the next set of nodes. It uses the equivalent formula D(a,b)=cos(a−b)−(1−C)sin(a)sin(b) with the [rational quarter-degree enclosures](../../../rotational-rings/strips_driver.py). Fixed-point upper products are rounded up. Intermediates in the 64-bit integer arrays are below 10¹³. For each threshold we check every choice of the requisite number of marked links. Further restrictions can only lower that supremum.

Run `python -IB replay.py` with NumPy. [Exact upper bounds](REPLAY.txt)
