# Common shears of positive affine-thickness wedges

For 36 explicitly specified convex eleven-gons with positive affine thickness profiles, the minimum number of stable facets over every common shear and every positive height is exactly two. Each resulting solid has thirteen facets. The shape of the polygon and its thickness gradient are fixed separately in each of these 36 results. Other choices can still yield a monostable wedge.

Run `python -B exact_shear.py` with `all_shears.json` beside it. The replay uses rational arithmetic and the Python standard library. It reconstructs the exact uniform-volume centroid, excludes a single strictly stable facet over the entire shear plane at all heights, and checks a rational finite-height example attaining two for each profile.

## Height reduction

Translate the base polygon Q to its uniform **area** centroid. Write its normalized positive affine thickness as f(q)=1+v·q. Integration over the vertical fibers gives the horizontal **volume** centroid c=Cov(Q)v. The cap midpoint is affine and its value at c is the vertical volume centroid. Translate the solid by this full centroid. If x=q−c, write u_i·x≤1 for the centered polygon, and put a=−v/(1+v·c). The centered solid then has two cap inequalities and eleven wall inequalities with polar normals

    (a+m,t), (a−m,−t), (u_i,0),

where m runs over the whole common shear plane and t>0 runs over inverse heights. The vertical fiber in these coordinates has length 2(1−a·x)/t and midpoint −m·x/t. Positivity of the thickness and strict planar convexity make every one of the thirteen facets genuine.

Wall blocker comparisons do not depend on t. For a cap, the excess dot product of a potential wall blocker over its squared norm decreases by t² from the planar value. The corresponding excess for the other cap decreases by 2t². Thus a strictly positive set of planar blockers at t=0 survives at sufficiently small finite t. Conversely any weakly blocked cap at positive t must have a **strictly** positive planar blocker excess. These statements justify using open disks even when a three-dimensional foot lies on a facet edge.

## Exact decision on the entire shear plane

Calculate S, the walls strictly stable against every other wall alone. A wall i in S fails to be strictly stable in the solid precisely when

    |u_i·m| ≥ |u_i|²−u_i·a.

Thus each wall required to be weakly blocked chooses one of two closed halfplanes. For a cap + to be weakly blocked at finite height, its planar position a+m must lie strictly inside a disk with diameter [0,u_j] for some wall j, or it must be strictly blocked by the other cap. In shear coordinates the wall disk has center u_j/2−a and radius |u_j|/2. The other-cap disk has center −a/2 and radius |a|/2. The cap − uses the reflected list. At least one cap is blocked if at most one facet is strictly stable, so every candidate shear lies in the explicitly bounded search square used by the verifier.

If the putative sole stable facet is a cap, enforce all wall halfplane choices and require one cap disk; changing m to −m exchanges the two cap labels. If it is a wall, allow that one member of S an exception, enforce the remaining wall halfplanes and require a disk for each cap. A wall outside S cannot be strictly stable because a wall already weakly blocks it.

Each sign choice clips the rational search square to a convex polygon, retaining lower-dimensional boundaries. To intersect that polygon with an open disk, compute its squared distance from the disk center, by orthogonal projection onto each edge and exact clipping to its segment. For two open disks with centers c_i and squared radii D_i, define q_i(x)=|x−c_i|²−D_i. Their difference is affine. Split the polygon along q₁=q₂. On each part minimize the larger q_i by a single squared-distance calculation. A joint open-disk point exists exactly when one of those minima is negative. For the recorded controls every possible one-stable case fails.

The constructive search screened 800,000 shear/thickness choices over 100 polygon seeds, then allowed all polygon vertices and both cap parameters to vary. A separate continuation started from planar polygons with a single stable polar vertex and moved the proposed cap midpoint toward the true moment constraint. Neither search yielded a thirteen-facet monostable witness.

## All thicknesses over particular bases

For one rational eleven-gon, an additional certificate covers every admissible affine thickness, every common shear, and every height. Run `python -B rational_base.py`. The input polygon is listed in the script. With origin at its area centroid, the set of slopes v for which 1+v·q stays positive is the interior of the negative of the polygon’s polar. The verifier covers its closure using 140 triangles obtained by subdividing its fan from zero, to depth at most two. It encloses c, a and every wall support on each triangle. If at least one cap fails strict stability, the shear obeys |m|≤max_i |u_i|+|a|. For the entire permitted range of magnitudes, 48 intervals cover its unsigned direction, parameterized in quadrants by the rational slope between zero and one. On each such interval it exhibits at least two distinct walls strictly stable against all other walls and both caps.

[The regular-base theorem](REGULAR.md) proves the corresponding obstruction for every true regular n-gon with n≥7. Its finite checker is separate from the rational eleven-gon certificate.

An additional numerical sweep tested nonzero shears on eleven-wall prunings of the known 17- and 16-face affine-thickness controls. No monostable thirteen-face candidate passed the planar checks.
