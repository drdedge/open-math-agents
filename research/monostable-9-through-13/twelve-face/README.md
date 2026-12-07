# Twelve-plane pair deletions and affine metrics

Take the integer planes of Reshetov's Appendix A in their listed order. Delete any two, leaving 12. For every one of the 91 choices, the remaining polytope is bounded and has 12 active faces. Under arbitrary independent positive scaling of all three coordinate axes, the exact minimum is two strictly stable faces for every deletion pair (fast.py, fast.json). The exact calculation in audit.py finds at least two strictly stable faces under arbitrary positive scaling of any one coordinate axis, even at critical parameter values. In each deletion family some such stretch attains exactly two.

For a body with original centroid c and planes n_i·x ≤ b_i, set h_i=b_i−n_i·c. Applying any invertible linear map A sends the uniform volume centroid to Ac. In the original coordinates the transformed centroid's foot on plane i is

    c + h_i M n_i / (n_iᵀ M n_i),     M = A⁻¹ A⁻ᵀ.

Thus strict stability on face i is equivalent to all inequalities

    h_j n_iᵀ M n_i − h_i n_jᵀ M n_i > 0      (j ≠ i).

On a coordinate ray M=diag(t,1,1) or a permutation, each inequality is affine in t. Intersecting the strict half-lines gives the open interval where i is stable. The sweep counts covers at each interval and each endpoint separately for t>0.

For general diagonal metrics rescale the three diagonal entries to sum to one. In this triangle each facet's region of strict stability is a convex polygon, possibly empty. diagonal.py processes these regions sequentially, preserving the cells where the current count is at most one. Each new polygon splits each retained cell by successive rational half-plane clipping. Cells of zero area are discarded, which suffices for the nondegenerate problem: a body with strict signs and one stable face would have an open neighborhood of such metrics. An identically zero comparison precludes strict stability on that facet. The output lists rational sample metrics for any surviving positive-area cells, by their first two normalized diagonal entries.

To replay, run python audit.py and python diagonal.py in this directory. The only external file used is the adjacent monostable/reshetov_check.py for integer vector operations. Vertex enumeration uses exact triple-plane intersections. Face integration cones each polygon edge through the face barycenter and origin.

The independent fast.py checker retains exact projective integer vertices throughout clipping. It forms the line arrangement of all edges of full-dimensional stability polygons. Along each line in the open metric simplex, it checks every arrangement vertex and a positive linear combination of each pair of consecutive projective vertices. These samples meet every open edge. The count of strictly stable facets is lower semicontinuous. If the arrangement has an interior wall, the closure of each open chamber meets an interior wall, so its count is at least that of a wall point. In the absence of walls the barycenter suffices. This method also covers degenerate metrics in the sense of boundary foot positions, while retaining positive metric eigenvalues. walls.py separately checks all original comparison lines directly.

The optional affine_search.py tests general metrics heuristically. It found no strict single-stable example among 91 pair deletions. A zero margin from an ill-conditioned metric has no evidential value.
