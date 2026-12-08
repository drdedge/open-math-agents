# A rational fourteen-face monostable solid

This convex polyhedron has 24 rational vertices and fourteen exposed facets. The orthogonal projection of its uniform volume centroid lies strictly inside face 0. For every other face the projection strictly violates a supporting inequality. The example was obtained by deleting one plane of the [fifteen-face half-turn construction](../witness/planes.json) and deforming the remaining planes.

The polyhedron consists of the points x satisfying Nᵢ·x ≤ 10000 for each of the fourteen integer rows in [planes.json](planes.json). The [vertex file](vertices.json) gives the coordinates in the same axes as exact rational strings.

Run `python -IB replay.py` with standard-library Python. The replay solves every nonsingular triple of support planes and compares the feasible intersections with the entire vertex file. The shared geometry routine checks boundedness and exposure, triangulates each facet about its vertex average, and integrates the volume and first moment of the tetrahedra formed with the origin. After translation to the resulting centroid, write the inequalities pᵢ·x ≤ 1. The foot on face i is pᵢ/|pᵢ|². The maximum over j≠i of pⱼ·pᵢ/|pᵢ|²−1 is negative exactly at face 0 and positive at every other face. Every absolute gap exceeds 0.0010973. [Replay output](REPLAY.txt)

## Dropping another plane and stretching the axes

Each single-plane deletion leaves a genuine thirteen-facet solid. Every invertible positive coordinate stretch of each deletion has at least two strictly stable facets. A rational diagonal metric attains two for each of the fourteen solids. This is an exclusion for the three axes of the integer input.

Run `python -IB diagonal_deletions.py`. Each deletion is recentered at its own uniform-volume centroid. For centered polar vectors pᵢ, independent positive coordinate stretches give a diagonal metric with positive weights wₖ. A weak blocker j of i requires Σₖ wₖ pᵢₖ(pⱼₖ−pᵢₖ)≥0. Scaling all three weights together does not change any sign, so the weights range over the interior of a triangle. If a foot is outside its facet or on its boundary, at least one of its adjacent facet inequalities weakly blocks it, since those edge halfplanes cut out the facet polygon. The checker recursively clips the triangle against every neighboring blocker choice for each candidate surviving label. Only points supported entirely on a zero-weight coordinate are discarded; feasible segments and points with positive weights are retained. The final metric checks use every other facet. The reported factors act on polar normals, and surviving labels are indexed consecutively from zero after removing the specified original plane. [Deletion replay output](DIAGONAL-REPLAY.txt)

For deletions 8 and 9 the exact minimum remains two under every nonsingular affine image. The [full affine replay](affine/replay.py) exhausts all thirteen choices of a unique stable face and checks attaining rational metrics for both bodies.
