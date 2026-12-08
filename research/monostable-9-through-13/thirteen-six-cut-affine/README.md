# A six-vertex cut stays bistable under changes of metric

The [rational six-vertex cut](../thirteen-four-vertex-cuts/six-vertex-control.json) of the solid with planes 9 and 10 removed has a second stable face with a margin between 16 and 17 parts per billion. Even so, the minimum number of stable faces over all its nondegenerate invertible affine images is exactly two. Run `python -IBS replay.py` to reconstruct the vertices, integrate the centroid and verify the thirteen integer certificates, one for each possible unique stable face. The certificate checks strict projection inequalities in a positive definite metric using the [affine verifier](../thirteen-three-cut-affine/README.md).

## Independent perturbations of every plane

Translate the volume centroid to zero and write the solid as aᵢ·x≤1. Put R=maxᵢ|aᵢ|. Suppose all thirteen planes remain facets. If the centroid-relative polar normals of a second nondegenerate homogeneous body differ from the corresponding aᵢ by at most R/28 in Euclidean norm, it also has at least two stable faces.

To see this, take the disjoint index sets {11} and {9,12}. For every i in either set and every j outside that set, the replay verifies |aᵢ|²−aᵢ·aⱼ > (3/20)R². With a perturbation at most δR on each normal, the difference changes by at most (4δ+2δ²)R², which is less than (3/20)R² for δ=1/28. After perturbation, a maximal-length polar vector within each set also clears every other vector in the same set by Cauchy–Schwarz, strictly because distinct facets have distinct polar vectors. Its perpendicular foot is strictly interior. This supplies two distinct stable faces even when the two nearly parallel facets exchange stability.

There is also a neighborhood specified before recomputing the centroid. Use the original centroid as the coordinate origin for both bodies. Replace every aᵢ by aᵢ+eᵢ, with all right sides still one. Assume |eᵢ·v|≤t=1/560 for every original vertex v and every i. This allows independent changes to all planes. Convexity gives the same bound throughout the original solid P. Its centered inball of radius 1/R implies |eᵢ|≤tR. The new body Q contains P/(1+t) and is contained in P/(1−t). For the second inclusion, the gauge maxᵢ aᵢ·x is one on the boundary of P, so the new gauge there is at least 1−t.

The first moment of P/(1+t) about zero vanishes. The centroid C of Q is therefore bounded by integrating over the shell between the two homothetic copies of P. In every direction aᵢ+eᵢ the absolute scalar product on the outer copy is at most (3+t)/(1−t), using the verified bound |aᵢ·v|≤3 at all original vertices. Divide the volume of the shell by the volume of the inner copy to obtain

    |(aᵢ+eᵢ)·C| ≤ s = (3+t)/(1−t) · (((1+t)/(1−t))³−1).

The new centroid-relative vector is (aᵢ+eᵢ)/(1−(aᵢ+eᵢ)·C). Its distance from aᵢ is at most R(t+s)/(1−s), which the verifier checks is below R/28. Thus the same two disjoint sets force distinct stable faces throughout this neighborhood whenever all thirteen facets survive.

## Varying the cutting plane

For the same starting solid with planes 9 and 10 deleted, every single cut removing exactly six vertices and retaining all thirteen facets has at least two strictly stable faces. There are 110 distinct realizable masks. Run `python -IB cuts.py` to regenerate their full list, construct a strict witness for each mask, and verify every plane in its sign chamber. The six-vertex cap consists of its six removed vertices and all crossing-edge tips. The replay triangulates it from one removed vertex using the same facet incidence calculation and polarized projection bounds as in the [five-vertex pilot](../thirteen-five-polarized-pilot/README.md). A connected set of six vertices in the simple starting polyhedron has at most eight crossing edges, since each vertex has degree three. The exact cone ray calculation uses six as the removal count.

All 110 masks pass at the first proof stage. The near-bistable sample's chamber is covered by a single initial simplex. The earlier retained-hull census certifies 29 of these 110, so this adds 81 distinct exclusions. [Cut replay](CUT-REPLAY.txt)
