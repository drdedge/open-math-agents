# Affine images of three ten-facet rank-three controls

The minimum number of stable faces is exactly two over all nondegenerate affine images of each of controls 545, 546 and 547. Every test uses the uniform-volume centroid of the ten-facet solid. The result leaves open other ten-facet shapes.

| Control | Stable faces in original coordinates | Stable labels of attaining affine image |
|---|---:|---|
| 545 | 8 | 3, 9 |
| 546 | 9 | 6, 9 |
| 547 | 8 | 2, 6 |

Run `python -B replay.py` in this directory with its sibling `ten-affine-controls/` present. The standard-library checker reconstructs the bounded solid and its exact centroid from each integer input, verifies the stable labels for its saved invertible integer metric factor and checks a finite exclusion tree for each of its ten potential stable labels. The adjacent-blocker argument and dependence certificates are derived in the sibling directory’s README. Input and output labels are zero-based.
