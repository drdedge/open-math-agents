# Testing opposite edges of the centered cap polar

A homogeneous pyramid or proper homothetic frustum has at least two strictly stable facets in each of the following cases. All heights, displacements of the cap centers, positive tapers, and invertible affine images are included.

| Sides of the base | Lower bound g for the opposite radius | Longest permitted cyclic arc D |
| --- | --- | --- |
| At most 11 | 191/200 | 6 |
| At most 12 | 99/100 | 7 |

Take the planar polar K of the base about its **area centroid**, with vertices uᵢ in cyclic order. For each vertex, follow the ray pointing in the direction −uᵢ to its boundary hit −λᵢuᵢ. Require λᵢ≥g. For each vertex j of the smallest face containing the hit, require **both** arcs from i to j on the boundary cycle to contain at most D edges. A hit on a vertex tests that single vertex. This finite test is invariant under invertible planar linear transformations, including the linear isomorphism from K to the centered lateral normal polygon used in the [frustum coordinates](README.md).

The second row contains an open neighborhood of *every* centrally symmetric twelve-gon. At such a polygon all λᵢ=1 and the hit is precisely the vertex six positions away. Under a sufficiently small perturbation the hit can move onto either incident edge. Its endpoints are then five, six or seven positions away. Strict convexity, cyclic ordering, the centroid and all opposite radial lengths persist continuously. The same reasoning applies to centrally symmetric caps with fewer even sides. The first row contains an open neighborhood of every affine-regular eleven-gon, whose opposite hits are interior to the edge five to six positions away and have λᵢ=cos(π/11)>191/200.

## Proof

Use the proof and notation of the [eleven-gon obstruction](ODD.md), writing S=|s|, L=|c|/S, R=max |wᵢ| and Cⱼ=cos(π/j)ʲ. Three changes extend that argument.

1. Each −g uᵢ lies in K by convexity. In place of the opposite midpoint, take the convex combination of the tested endpoints equal to −λᵢuᵢ. For a lateral blocker X of the large cap, this gives an endpoint Y with Q=Y·e≥S+g(S+P), where e=s/S and P=−X·e≥[(b+1)L²−1]S. Thus R≥Q≥(1+4g)S. For a maximum w=Rd the same construction gives an endpoint Z with −Z·d≥gR−(1+g)S, since R>S. Relative to their respective starts, these endpoints have both cycle arcs of length at most D.
2. The farthest-vertex path in that proof now has at most D edges, giving the upper bound C_{D+1}. The two opposite-start paths together use at most D edges up to their first meeting, giving C_{D+2} after including the initial and final projection angles. For both rows the exact scalar comparisons are

       g−(1+g)/(1+4g) > C_{D+1},
       3g²(1+4g)/(4+g)² > C_{D+2}.

   As before, either the first comparison directly contradicts the path bound or R/S≤(bL+1+g)/g. In this residual case the second comparison excludes b≤25. In particular it excludes the pyramid case b=3. For the pyramid the base-stable argument involving a maximum lateral and −g uᵢ also applies directly with b=3. There is no smaller cap to test.
3. A proper frustum has at most 14 facets here, so the two antipodal cap paths use at most 13 edges up to their first meeting. The substitution of C₁₃<7/10 in both cap arguments suffices. For the base-stable proof at small taper, 18(1−g)<1 holds for both rows. For the large-b residual bound, b−t≤2 and b≥25 give the same lower bound 25·23/[((26+g)/g)²+1]>7/10. All monotonicity estimates in the eleven-gon argument hold because g(1+g)>1 and 26g>24. The equal-cap case follows from the [prism theorem](../oblique-prisms/THEOREM.md).

Run `python -IBS opposite_replay.py` alongside `odd_replay.py`. It checks the constant comparisons and two nonsymmetric integer cap polygons, using their exact area centroids and polar vertices. The twelve-gon gives an explicit admissible 13-facet pyramid class. The eleven-gon also gives an admissible 13-facet frustum class.
