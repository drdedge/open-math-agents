# Nine-face trees 280 and 281

Run `python -B replay.py` in this directory. The program tests all nine possibilities for the label minimizing the root support in each tree. The pure Gram certificates handle the shallow cases and label 8. The remaining labels use integer dual certificates for mixed homogeneous facet moments. Every ray in the proof goes to a facet guaranteed by the blocker tree, and every adjacent face pair used by the verifier has a unique possible blocker.

For the two capped cases on tree 281, [the covariance argument](../nine-weighted/covariance.md) proves that every first moment S is at most 6/5 and that every total mixed second moment is at least 4/3. The program also bounds the moments of nonnegative affine slacks and their complements on a polygonal facet triangulated from a certified ray point v. In every such triangle, writing f=(e,b,c) and g=(d,r,s) for their values at the vertices starting at v, the exact identity

    12 E(fg) − 3d E(f) − 3e E(g) = (b+c)(r+s) + br + cs

gives a nonnegative right side. The same bound holds on the whole facet by averaging the triangles. Multiplying by the positive ray denominator expresses the inequality linearly in the lifted Gram entries. For the residual, all normalized Gram entries have magnitude at most one. The facet mass is at most 3/4, first moments are at most 6/5, and each local second moment is at most 4 times a first moment because every slack lies in [0,4].
