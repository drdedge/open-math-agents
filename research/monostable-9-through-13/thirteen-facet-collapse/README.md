# Removing a small facet from a rational monostable body

Run `python -B paired_replay.py`. The input stores fourteen integer vectors n giving planes n·x ≤ n·n. Both the parent and the body obtained by removing plane 4 have nonempty facets for every retained plane. The checker integrates the uniform volume and centroid by exact tetrahedral decomposition and tests all facet projections.

The parent has one stable facet, label 10. The thirteen-face body has two stable facets, labels 2 and 9 with the surviving facets numbered consecutively from zero. Removing the plane adds between 7.20 and 7.21 parts per million of the final volume. The exact volume ratio is also in the input. For either body, these labels persist for every reference point along the segment joining the two volume centroids. For each unstable face the checker exhibits a common strict blocker at both endpoints and uses linearity along the segment.

## All thirteen planes can move independently

Run `python -B robust_pair.py`. Center the thirteen-face control at its volume centroid and write its inequalities as a_i·x ≤ 1. For each coordinate k let r_k be the greatest |x_k| over its vertices. If every coordinate of every normal changes by at most 1/(4096 r_k), then facets 2 and 9 both remain strictly stable at the new volume centroid. This box has 39 independent entries; normalizing the offset to one represents changes of plane orientation and distance.

For ε=3/4096, the perturbed body lies between the homothetic copies of the original with scales t=1/(1+ε) and s=1/(1−ε). The gauge changes by at most ε on the original body. The inner copy has zero first moment, so coordinate k of the new centroid has magnitude at most s r_k (1−(t/s)³). Interval arithmetic encloses each centered support h_i=1−a_i·c and proves it is positive. It then verifies h_i(a_i·a_j)−h_j(a_i·a_i)<0 for i in {2,9} and each j≠i. These signs put each of the two projected centroids strictly inside its own facet.

### Stronger bound from directional support

Run `python -B robust_support.py` to verify the larger box with coordinate bounds 1/(1500 r_k) for all thirteen planes. With the same homothetic scales, the new centroid belongs to s(1−(t/s)³) times the original centered body. The verifier bounds each foot slack in its own linear direction by maximizing over the original vertices and bounding the coefficient changes with rational intervals. Both stable faces persist throughout the larger box.

Run `python -B local_replay.py` to reconstruct an explicit perturbation of facet 2 and its eight neighbors. The other four planes retain their original integer coordinates. Both the initial and final solids have thirteen genuine facets, twenty-two vertices and strictly stable labels 2 and 9. For centered polar points y_i, the second-smallest of the thirteen maxima of (y_i·y_j)/|y_i|²−1 over j≠i increases from roughly −0.032843652 to −0.027938224. All eleven other facets retain strict blockers. This is an improvement in the specified score for an individual solid.
