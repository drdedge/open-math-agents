# Uniform lower endpoints for the downward polar component

A thirteen-face half-turn candidate with six nonroot orbits must have d>417/1250, where −d is the smallest axial component of its polar normals. For maximum depth five the stronger bound is d>169/500. The verifier allows arbitrary horizontal orientations. Its width argument uses only the path to one lowest normal, and the negative disk estimate covers all other strips through their maximum depth. Run `python -IBS replay.py` with Python and a C++17 compiler.

Normalize the axial stable plane to z=1. The five- and six-depth angular bounds and the root centroid representation give d≥1/3. A side orbit of polar length n and inclination α imposes a centered horizontal strip of half-width (1/n−z cos α)/sin α. A horizontal normal component of zero gives no finite horizontal width. The origins of the horizontal sections lie on the common symmetry axis.

## Positive width via inclination recursion

For each of forty slabs t∈[j/40,(j+1)/40] in [0,1], find W such that some ancestor on the path to the lowest orbit has strip half-width at most W throughout the following pointwise sense: at each t in the slab at least one ancestral strip has half-width at most W. The choice of strip may depend on t.

Suppose instead that for some t all those half-widths exceed W. Every such ancestor must then satisfy n(W sin α+t cos α)≤1. The checker partitions inclination into all 720 quarter-degree bins. In each bin it bounds the coefficient in parentheses below over both the bin and the height slab. When this lower bound is positive its reciprocal is an upper bound on the length; otherwise the trivial length bound of one suffices.

Starting at the vertical unit root, propagate an upper bound on each new normal's length into each inclination bin. For each previous bin the blocker inequality multiplies the previous length upper bound by the cosine of the smallest inclination difference between the two bins, clipped below at zero. Take the maximum of these products over predecessor bins. Before applying the width constraint at the new depth, test whether any bin can reach a downward component of 1/3. If every end depth up to the specified path length fails, the simultaneous-width assumption is impossible. Every accepted width in the bisection is proved by this integer test. The terminal width is unrestricted; the cap on norm from the proposed common width applies only to prefixes that precede a tested endpoint. A first-depth endpoint cannot have negative axial component.

## A disk in each lower section

For a maximum depth k, every normal satisfies 1/n≥cos(α/k)^(−k). Shorter paths may be padded with zero inclination differences for Jensen's inequality. If 1/3≤d≤D, then 1/n≥−cos α/D as well. At z=−s/d, with 0≤s<1, let K(s) be the inradius of the centrally symmetric section divided by 1−s. For each row,

    normalized strip radius = (1/n+s cos α/d) / ((1−s) sin α).

This function is nondecreasing in s since the row's axial component is at least −d. So is their minimum K(s). At each negative slab's lower s endpoint, the checker obtains a lower bound on K(s) by minimizing over all inclination bins. In each bin let u lower-bound 1/n by the two preceding estimates, let c lower-bound cos α, and let σ upper-bound sin α. A valid lower bound uses the larger of u/σ and [u+s c/d′]/[(1−s)σ], where d′=1/3 if c<0 and d′=D otherwise. The first term uses monotonicity from s=0; it also keeps the bound positive.

## Comparing axial first moments

Put C(x)=1−(1−min(x,1))² for x≥0. A centered strip of half-width W can retain at most the fraction C(W/r) of a centrally symmetric convex section containing a centered disk of radius r. One proof dilates each half-section towards its furthest point from the strip centerline. See the [section-area derivation](../../AREA.md).

If y=−s/d and 0≤t≤1, scaling the section S(y) by g=(1+dt)/(1−s) contains S(t), because every axial component is at least −d. Intersect this scaled polygon with the ancestral strip of width W(t). Writing A for section area gives

    A(t) ≤ A(y) (1+dt)²/(1−s)² · C(W(t)/[(1+dt)K(s)]).

For P=∫₀¹t A(t)dt, integrate the upper strips first. The necessary zero-centroid condition becomes

    ∫₀¹ s(1−s)²/I(s) ds ≤ d²,
    I(s)=∫₀¹ t(1+dt)² C(W(t)/[(1+dt)K(s)]) dt.

The checker upper-bounds the positive weight with D and integrates it exactly on each height slab. It upper-bounds C using the certified slab width, the lower bound on K(s), d≥1/3 and the slab's lower positive height. The negative weight s(1−s)² is also integrated exactly. The resulting rational lower bound strictly exceeds D² for each entry in the [replay](REPLAY.txt).
