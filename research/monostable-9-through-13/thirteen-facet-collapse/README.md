# Removing a small facet from a rational monostable body

Run `python -B paired_replay.py`. The input stores fourteen integer vectors n giving planes n·x ≤ n·n. Both the parent and the body obtained by removing plane 4 have nonempty facets for every retained plane. The checker integrates the uniform volume and centroid by exact tetrahedral decomposition and tests all facet projections.

The parent has one stable facet, label 10. The thirteen-face body has two stable facets, labels 2 and 9 with the surviving facets numbered consecutively from zero. Removing the plane adds between 7.20 and 7.21 parts per million of the final volume. The exact volume ratio is also in the input. For either body, these labels persist for every reference point along the segment joining the two volume centroids. For each unstable face the checker exhibits a common strict blocker at both endpoints and uses linearity along the segment.

## All thirteen planes can move independently

Run `python -B robust_pair.py`. Center the thirteen-face control at its volume centroid and write its inequalities as a_i·x ≤ 1. For each coordinate k let r_k be the greatest |x_k| over its vertices. If every coordinate of every normal changes by at most 1/(4096 r_k), then facets 2 and 9 both remain strictly stable at the new volume centroid. This box has 39 independent entries; normalizing the offset to one represents changes of plane orientation and distance.

For ε=3/4096, the perturbed body lies between the homothetic copies of the original with scales t=1/(1+ε) and s=1/(1−ε). The gauge changes by at most ε on the original body. The inner copy has zero first moment, so coordinate k of the new centroid has magnitude at most s r_k (1−(t/s)³). Interval arithmetic encloses each centered support h_i=1−a_i·c and proves it is positive. It then verifies h_i(a_i·a_j)−h_j(a_i·a_i)<0 for i in {2,9} and each j≠i. These signs put each of the two projected centroids strictly inside its own facet.
