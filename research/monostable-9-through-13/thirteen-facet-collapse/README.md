# Removing a small facet from a rational monostable body

Run `python -B paired_replay.py`. The input stores fourteen integer vectors n giving planes n·x ≤ n·n. Both the parent and the body obtained by removing plane 4 have nonempty facets for every retained plane. The checker integrates the uniform volume and centroid by exact tetrahedral decomposition and tests all facet projections.

The parent has one stable facet, label 10. The thirteen-face body has two stable facets, labels 2 and 9 with the surviving facets numbered consecutively from zero. Removing the plane adds between 7.20 and 7.21 parts per million of the final volume. The exact volume ratio is also in the input. For either body, these labels persist for every reference point along the segment joining the two volume centroids. For each unstable face the checker exhibits a common strict blocker at both endpoints and uses linearity along the segment.
