# A rational fourteen-face monostable solid

This convex polyhedron has 24 rational vertices and fourteen exposed facets. The orthogonal projection of its uniform volume centroid lies strictly inside face 0. For every other face the projection strictly violates a supporting inequality. The example was obtained by deleting one plane of the [fifteen-face half-turn construction](../witness/planes.json) and deforming the remaining planes.

The polyhedron consists of the points x satisfying Nᵢ·x ≤ 10000 for each of the fourteen integer rows in [planes.json](planes.json). The [vertex file](vertices.json) gives the coordinates in the same axes as exact rational strings.

Run `python -IB replay.py` with standard-library Python. The replay solves every nonsingular triple of support planes and compares the feasible intersections with the entire vertex file. The shared geometry routine checks boundedness and exposure, triangulates each facet about its vertex average, and integrates the volume and first moment of the tetrahedra formed with the origin. After translation to the resulting centroid, write the inequalities pᵢ·x ≤ 1. The foot on face i is pᵢ/|pᵢ|². The maximum over j≠i of pⱼ·pᵢ/|pᵢ|²−1 is negative exactly at face 0 and positive at every other face. Every absolute gap exceeds 0.0010973. [Replay output](REPLAY.txt)
