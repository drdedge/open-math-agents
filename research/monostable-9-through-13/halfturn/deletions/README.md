# Affine images of all 105 two-plane deletions

Removing any two distinct planes of the 15-face half-turn witness leaves a bounded solid with thirteen facets. Each of the 105 deletions has a rational invertible affine image with exactly two strictly stable faces at its actual uniform volume centroid.

For each of the four deletions (1,14), (7,8), (6,9), and (2,13), the minimum over all nondegenerate affine images is exactly two. The half-turn exchanges the first two deletions and the last two. The remaining affine families have attaining examples here; their optimal counts were not determined by this replay.

Run `python -IB replay.py` using standard Python. The checker reads the original planes from ../witness/planes.json and recomputes vertices, facet incidences and tetrahedral volume moments with the sibling ten-affine-controls/proof_core.py. Indices of deleted planes are zero-based in the original list, with the axial cap at zero. The integer metric factors act on the chart in which the transverse divisor has been absorbed into the coordinate change. Stable-face labels in the data are zero-based in the retained list. Each recorded affine factor is invertible and every maximum blocking margin has strict sign.

The original Euclidean metric attains two stable faces for two deletions. Across all 105 unchanged metrics the stable-count distribution is printed in REPLAY.txt. For the two representative deletions with complete lower bounds, the checker exhausts all thirteen choices of a sole stable label and all adjacent blocker branches. Each terminal contradiction uses a blocker cycle or an exact nonnegative linear dependence among strict affine-metric inequalities. The half-turn carries each exclusion to its mate.
