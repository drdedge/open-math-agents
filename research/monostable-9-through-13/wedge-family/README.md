# Wedges with affine thickness

Two nonparallel cap planes can give a homogeneous monostable wedge. The strict positive-thickness control has 17 facets. A 16-facet control reaches zero thickness along one supporting edge. These examples concern the wedge family and leave the overall 14-facet upper bound unchanged.

The general [weighted centroid reduction](REDUCTION.md) gives the exact cap and side tests for a prism cut by two nonparallel planes. For opposite caps z=±Lf(q), the side tests reduce to projected polygon stability about the centroid weighted by f. A [chord argument](CYCLIC.md) gives at least two stable side faces for any cyclic base containing its circumcenter, for every positive affine thickness and scale.

## Exact examples

Run the following commands from this directory with Python's standard library.

| Command | Verified geometry |
|---|---|
| `python -IBS exact19.py` | A polygon symmetric about its horizontal axis, with 17 side faces, two caps and one stable side. |
| `python -IBS exact17.py` | An asymmetric 15-sided base, a strictly positive rational affine thickness, and one stable side. |
| `python -IBS exact16.py` | A 15-sided base with thickness zero precisely along one supporting edge. Fourteen side faces have positive area. Exactly one side is stable. |

Each example has both cap feet strictly outside the polygon. For the 17-facet example, both coefficients of the normalized affine thickness f=1+c·q are determined by the two linear centroid equations in the supplied integer coordinates. The optional vertical multiplier is fixed in the checker. The 16-facet example uses the supporting slack of edge 11 as its thickness and vertical multiplier 100. Its cap planes intersect along that same edge.

## Excluding all densities for a fixed base

Place the ordinary area centroid of the projected polygon Q at O. If Σ is its uniform area covariance, the weighted centroid for the density 1+c·q is Σc. Positivity allows c in the interior of the negative polar of Q. The closed attainable region K therefore has one vertex for each supporting edge, given by the centroid weighted by that edge's affine slack. The checker uses this larger closed region, permitting thickness zero at a boundary point when computing candidate centers.

For g in K, every radial minimum of distance to g occurs in an open edge. At a vertex v the neighboring edge directions span a cone containing g−v, so at least one of these directions strictly decreases squared distance. Every edge has at most one interior radial minimum. If only one edge contains such a minimum, the squared distance around the boundary increases from that edge to a single maximum vertex and then decreases to the starting edge. Along an edge a→b with d=b−a, monotone increase means d·g≤d·a. Monotone decrease means d·g≥d·b. These weak inequalities include endpoint tangencies. Enumerating the starting edge and the split between increasing and decreasing edges gives every possible one-stable case. The checker clips K against the corresponding closed halfplanes. If all the intersections are empty, every strictly positive thickness yields at least two stable sides for the symmetric caps, independently of their vertical scale.

The same conclusion about the number of planar stable edges holds for a normalized density that vanishes somewhere on the boundary. For the three-dimensional conclusion each certified side must have positive area. The positive-thickness family guarantees this for each base edge.

The integer implementation takes polygon moments by signed triangle integration. Write A=Σ det(a,b), m=Σ det(a,b)(a+b), and X=Σ det(a,b)[aaᵀ+bbᵀ+(a+b)(a+b)ᵀ], summing over oriented edges. Then the uniform first and second moments are m/(3A) and X/(12A). The centroid weighted by the edge slack h−n·q is the rational point with homogeneous coordinates (4hm−Xn, 12Ah−4n·m). Homogeneous integer clipping preserves intersections that are points or segments.

## Finite families

Run `python -IBS projection_families.py` to reconstruct and test the 195 projected bases from each of the Reshetov solid, its paired parent control and the corresponding thirteen-face deletion. All 585 are excluded for every positive affine thickness and every vertical scale with z-symmetric caps. See [counts by facet number](PROJECTIONS.txt).

Run `python -IBS pruning.py` to enumerate the 8-, 9-, 10- and 11-vertex subpolygons of the 19- and 17-facet controls. Each tested subpolygon retains its selected vertices in cyclic order. The 19-facet control permits reflection across y=0 to identify equivalent subsets. All 96,252 indexed subpolygons are excluded for every strictly positive affine thickness and vertical scale with symmetric caps. The individual counts are in the [replay output](PRUNING.txt).
