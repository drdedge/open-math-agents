# Affine images of the bistable three-vertex controls

Each of the 38 primary three-vertex controls with two stable facets has affine minimum exactly two among its nondegenerate invertible affine images. The original control attains two. For each of its thirteen possible choices of unique stable facet, a certificate excludes every positive definite metric realizing that choice. The controls are the rational cutting planes with margin scale 1, in the order of the [original census](../thirteen-three-vertex-cuts/REPLAY.txt).

Run `python -IBS replay.py` in this directory. The replay reconstructs all thirteen supporting planes of each cut, obtains the uniform centroid by tetrahedral volume integration, tests the untransformed feet, and checks every root certificate with integer arithmetic. An interior translation clears the halfspace denominators before integration. No numerical optimizer is required. [Certificate replay](REPLAY.txt)

For a nonsingular affine change of coordinates, the centroid transforms with the body. Its inverse transpose acts on the plane covectors and induces a positive definite symmetric form M on them. For centroid-relative offsets hᵢ and covectors nᵢ, an unstable foot on i violates an adjacent plane j and gives

    hᵢ nᵢᵀ M nⱼ > hⱼ nᵢᵀ M nᵢ.

Cauchy–Schwarz then implies a strict increase of nᵀ M n / h² along the blocker edge. A facet of maximal polar squared norm therefore has no blocker and is stable in a nondegenerate realization. In a realization with a unique stable root, all other facets admit such an edge, and every sequence of these strict increases ends at the root. The replay enumerates all adjacent choices for each selected nonroot facet. At a leaf it detects a cycle or verifies an integer positive dependence among the selected strict inequalities, their necessary consequences at the root or along an edge, and inequalities dᵀ M d > 0. This is the same [metric certificate](../twelve-affine/README.md) used on the pair-deletion controls.

This theorem varies the metric while fixing a primary clipping plane on each body. The [continuous three-vertex proof](../thirteen-path-cuts/README.md) varies the clipping plane in the original Euclidean metric. Joint variation of both parameters is a different family.
