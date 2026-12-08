# Truncated oblique double cones

Take the irregular hexagon with vertices (−5,−2), (1,−4), (6,−1), (5,2), (0,5), (−4,3) at height zero. Attach a pyramid on each side with apices (a,1) and (b,−1), then cut off the upper tip at height t. The midpoint m=(a+b)/2 lies strictly inside the waist throughout the certified region. An affine shear sets both apex projections to m. There are six lower triangles, six upper trapezoids and a hexagonal cap for 0<t<1.

Every invertible affine image of each such body has at least two strictly stable faces whenever 3/4 ≤ t < 1 and m lies in the closed seven-vertex polygon listed in REGION.txt. The polygon contains the entire square [−1/2,1/2]² and has area greater than 5.72.

Run `python -IB region.py` for the exact polygon and `python -IB interval.py` for the square check. Both use only the standard library.

## Uniform centroid and parameter check

Write p for the planar area centroid of the waist. In units of the waist area the upper part has volume I=t−t²+t³/3 and vertical first moment J=t²/2−2t³/3+t⁴/4. Its center at height z has planar coordinates (1−z)p+zm. The analogous lower cone contributes volume 1/3, horizontal moment (3p+m)/12 and vertical moment −1/12. Adding gives the exact mass V and vector first moment M.

For each facet n·x ≤ h and vertex v the replay tests hV−(1+c)n·M+cV n·v ≥ 0, with c=7/10. These inequalities give −cK ⊆ K for the solid centered at M/V. Every expression is affine in m and polynomial of degree at most four in t. The normals of the lateral faces have constant horizontal component and their vertical component is affine in m. The cap normal is constant, and its offset is t. The code interpolates at five equally spaced values of t and changes to the degree-four Bernstein basis. Nonnegative coefficients imply nonnegativity throughout the closed interval. It clips the waist by every coefficient inequality. The limiting value t=1 serves only to certify the interval endpoint.

## Blocker path

Reflection containment passes to the polar and through every invertible linear change of coordinates. Let a be a polar vertex of maximal Euclidean length. It is strictly stable by Cauchy–Schwarz and distinctness of polar vertices. If it were the unique strictly stable vertex, each other vertex u would have a blocker v with u·v ≥ |u|². Such a step strictly increases the norm even when equality holds, and consequently any path of blockers ends at a after at most twelve steps.

In the polar choose a vertex b maximizing the inner product with −a. Containment gives (−a)·b ≥ c|a|². Start the spherical path at −a, go to the direction of b and then follow blockers to a. The angles have sum at least π. The product of their cosines is at least c by cancellation of successive radius ratios. Pad the path with zero angles to length thirteen. Concavity of log cos bounds the product by cos(π/13)^13. This is strictly smaller than 7/10, since cos x ≤ exp(−x²/2) for 0 ≤ x < π/2, π>31/10, and 1+y+y²/2>10/7 for y=961/2600. This contradiction also covers boundary contacts.

The cosine estimate is the same path estimate used in the nine-face tree work. The new calculation uses the actual body-specific centered reflection constant uniformly over the parameter region.
