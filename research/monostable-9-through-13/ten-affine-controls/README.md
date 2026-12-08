# Affine metric search at the volume centroid of nine ten-face controls

**Every one of these nine ten-face controls has minimum exactly two stable faces over all its nondegenerate affine images.** The exact replay covers all 90 possible stable labels and verifies an attaining rational metric for every control.

The inputs are the nine rank-three, all-exposed integer polar configurations in the first ten-face capped-Gram obstruction set. Each specifies a body P by ten inequalities A_i·x≤1. The blocker tree at the original coordinate origin only specifies an interior point. The experiments here first compute the uniform-volume centroid of the actual solid. The results concern arbitrary invertible affine images of these nine solids.

## Geometry and finite cover

For numerical conditioning, choose a triple of input normals of greatest absolute determinant and express every normal in that basis, clearing the common denominator exactly. This is an invertible linear change, hence preserves the whole affine family. The original-coordinate Euclidean identity cases are checked separately. The checker enumerates all feasible intersections of three independent planes, reconstructs every facet and its adjacent edges, and partitions its pyramid from the interior origin into tetrahedra. Weighting tetrahedral centroids by their exact volumes gives the uniform centroid c. Write the centered inequalities as n_i·x≤h_i with h_i=b_i−n_i·c>0.

After a primal affine change with inverse linear part L and translation, the polar normals become Lᵀ n_i/h_i about the transported centroid. Thus the squared lengths and all pairings use Q=LLᵀ, which ranges over every positive-definite symmetric matrix. Facet j strictly blocks i exactly when

    h_i n_iᵀ Q n_j − h_j n_iᵀ Q n_i > 0.

This is linear in the six entries of Q. By Cauchy–Schwarz a blocker also has strictly greater squared polar norm, giving a further linear inequality after clearing positive denominators. A directed blocker cycle is impossible.

The polygon cut out on each face plane is the intersection of the edge halfplanes supplied by adjacent facets. If its orthogonal foot lies outside, at least one such neighbor strictly blocks. For each possible surviving stable label, the exclusion recursively chooses an adjacent blocker for every other label. It branches on every incident neighbor of the selected facet. A contradiction can be detected early. Positive definiteness supplies additional inequalities vᵀ Q v>0 for explicitly encoded nonzero integer v. The numerical generator suggests directions and positive dependences; every accepted leaf either contains a blocker cycle or gives at most seven row coefficients whose nonnegative nonzero combination annihilates all six coordinates. The exact checker recovers the dependence by integer cofactors and independently checks its signs and every annihilated coordinate. Such strictly positive inequalities cannot all hold. Coverage of all ten roots implies at least two face-plane projections lie on their respective closed polygons for every affine image. For a nondegenerate image those two projections lie strictly in facet interiors.

## Concrete affine images

For each control, trials.py samples 14,400 integer 3×3 matrices in balanced coordinates and scores the resulting Gram products. Each selected invertible matrix L is saved, so its image is an actual rational affine image. The best examples have exactly two stable facets. Full precision rational comparisons confirm both strict stability and strict violations on the other eight faces.

| Control | Number of stable facets in original coordinates | Stable labels of saved image |
|---|---:|---|
| 324 | 7 | 3, 9 |
| 341 | 7 | 8, 9 |
| 707 | 7 | 8, 9 |
| 712 | 7 | 0, 2 |
| 713 | 8 | 0, 7 |
| 715 | 7 | 3, 9 |
| 716 | 7 | 2, 7 |
| 717 | 5 | 0, 8 |
| 718 | 7 | 0, 5 |

From this directory, run `python -B replay.py` for the exact arithmetic reconstruction. Its inputs are the integer polar points, the recorded integer metric factors, and the compressed finite proof trees. The replay uses only the standard library.
