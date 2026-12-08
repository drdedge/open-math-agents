# Open normal perturbations of the three bistable Reshetov deletions

Delete plane 1, 9 or 10 from the fourteen Appendix A planes, numbered from zero. The normalized perturbation boxes below preserve thirteen facets. For every solid in each box, the minimum stable-face count at its uniform volume centroid over all invertible affine images with nondegenerate face equilibria is exactly two. The identity map attains the minimum. Each of the 39 input coordinates may vary independently throughout its stated range.

| Deleted plane | Radius for already centered normals | Radius for arbitrary input normals | Euclidean stable facets, original labels | Distinct strict circuits |
|---:|---:|---:|---|---:|
| 1 | 2⁻⁵⁶ | 2⁻⁶⁹ | 3, 10 | 1,897 |
| 9 | 2⁻⁶³ | 2⁻⁷⁶ | 10, 13 | 2,671 |
| 10 | 2⁻⁵⁴ | 2⁻⁶⁸ | 9, 11 | 3,034 |

Run `python -IB replay.py` from this directory. The standard-library checker reconstructs the deletion solids by exact volume integration and reads their branch certificates from the sibling `monostable-affine` directory. It uses the determinant and perturbation estimates from `ten-affine-neighborhoods`.

## Normalization

In the published axes retain the planes nᵢ·x ≤ nᵢ·nᵢ, and let c be the volume centroid of their intersection. Put hᵢ=nᵢ·nᵢ−nᵢ·c. Divide every vector nᵢ/hᵢ by the common positive scalar maxᵢ ‖nᵢ/hᵢ‖∞ to obtain the reference points Pᵢ. The raw radius δ applies to each coordinate difference |Qᵢⱼ−Pᵢⱼ| for the moving solid Qᵢ·x ≤ 1. Its centroid is recomputed after the perturbation. The centered radius applies directly when the moving normals are already expressed about their solid's volume centroid.

## Certificates

Some leaves of the original affine proofs use fewer than seven rows. Their sign dependencies can require a special position of the nominal normals. The three patch files replace these leaves by strict seven-row dependencies, blocker cycles, or small subtrees covering all available blockers at another facet. The verifier checks every branch against the computed edge neighbors and verifies that every row in a terminal dependency is licensed by its path or by positive definiteness of the affine metric. It checks all seven signed maximal minors at each of the listed distinct circuits using exact integer arithmetic. The reference row scales and the minimum rounded minor give the signed-minor perturbation bound used for the centered radius.

All three configurations have coplanar quadruples away from the supporting planes. For adjacency the verifier needs only supporting triangles. It enumerates each triple and verifies that the 22 supporting triangles have strictly separated remaining vertices. The 22 triangles cover every label and give exactly the 33 edges used in the affine search. Their oriented determinants change by at most 336r in a centered box of radius r. The verified oriented slacks preserve all 22 triangles and all 13 vertices. A three-dimensional convex hull with 13 vertices has at most 22 facets by Euler's formula, so these account for the entire perturbed hull.

For the Euclidean metric the maximum blocker gap at each face stays strictly on its nominal side of zero. This preserves the two indicated stable faces and gives the upper bound. For the lower bound every putative unique stable face is covered by its patched branch tree; every invertible affine map has a positive definite metric on the polar coordinates. The raw-radius test then encloses the centroid displacement by comparing the perturbed solid with two dilates of its nominal centered solid, exactly as in the sibling ten-face proof.
