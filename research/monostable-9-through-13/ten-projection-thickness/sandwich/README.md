# A projected-centroid obstruction for nested footprints

For each of the 42 control polygons P in the parent replay, any convex solid with orthogonal projection Q satisfying P ⊆ Q ⊆ (1001/1000)P has projected volume centroid c satisfying (−5,−1)·c > 0. Both dilations and all input halfplanes use the original coordinate origin. Any positive common dilation of the two bounds gives the same sign result. Q can be any convex footprint, including one with different edges or curved boundary. The inclusion is a condition on the entire projection. Applying it to a central section requires an independent bound on the projection.

Write g(x)=(−5,−1)·x and f for fiber length. Convexity makes f concave on Q and positive in its interior. For any footprint D write W(D)=∫_D max(−g,0) and L(D)=∫_D max(−g,0)². Let u denote the centroid of the measure with density max(−g,0) on Q. Jensen bounds the negative moment by W(Q) f(u). Also g(u)=−L(Q)/W(Q). With d=1001/1000, inclusion and homogeneity give W(P)≤W(Q)≤d³W(P) and L(Q)≤d⁴L(P).

For each 0≤t≤1, concavity gives f≥tf(u) on (1−t)P+tu. Integrating the positive part of g over these sets and then bounding it below by g gives

    ∫_Q max(g,0) f ≥ f(u) [3 ∫_P g + area(P) g(u)] / 12.

Indeed the Jacobian is (1−t)², and the affine integrand becomes (1−t)g(x)+tg(u). Integration in t gives coefficients 1/4 and 1/12. This layer-cake bound applies whether or not u belongs to P.

Run `python -IB replay.py` here. The replay triangulates each rational polygon, clips it to g≤0, and integrates affine and quadratic functions exactly using the parent replay's polygon routines. For all 42 controls it verifies

    [3 ∫_P g − area(P) d⁴ L(P)/W(P)] / [12 d³ W(P)] > 1.044.

It follows that the strictly positive excess of the positive moment over the negative moment rules out projected centroid zero. This extends the exact-footprint sign exclusion to the displayed inclusions. It gives no exclusion of an entire rooted blocker tree.
