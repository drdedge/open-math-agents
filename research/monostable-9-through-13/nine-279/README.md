# Nine-face tree 279

All nine alternatives have been excluded exactly. The replay command `python -B replay.py --compact --require-all` verifies the complete result and fails if a branch certificate is absent. The four lifted branches have independently checked compact positive-definite integer matrix certificates in `compact-data/`.

The parent tuple for labels 1 through 8 is (0,1,1,2,4,5,6,7). The root support label j minimizes the dot product with the root normal. Run `python -B replay.py` for an exact list of the currently excluded alternatives. It verifies adjacent `nine-moments/gram-parts/279-*.json.gz` proofs and the local `local-dual-*.json.gz` moment proofs using Python's standard library. The complete tree exclusion requires all nine alternatives.

The physical inequalities and uniform-slack recovery are adapted from `../nine-fork`, with the mixed signed-slack and covariance derivations in that directory and `../nine-moments/derivation.md`. All ray candidates and guaranteed common edges were recomputed for this tree. In a shortest, maximal-parent tree, a vertex whose entire current and deeper layers are descendants has its dot product maximized at its chosen parent. Nodes 1,4,5,6,7,8 have this property. In addition the root supports the root ray, and j supports the negative root ray. For each vertex i let C be the off-subtree nodes at depth at least depth(i)−1. All possible strict blockers lie in C. When C consists of the parent alone its plane shares an edge with the plane i: the projection of the centroid on plane i violates only that parent's constraint strictly, and the segment to a relative-interior point of the face crosses its boundary. In this tree such pairs are (1,0),(5,4),(6,5),(7,6),(8,7). The checker uses both orientations of these common edges in its zero-attainment scalar bounds.

A numerical solve minimizes a single simultaneous relaxation of all scalar and matrix inequalities, with the diagonal shift acting as the identity on each PSD block. An SDP termination status never establishes an exclusion. The checker reconstructs admissible rows from integer term provenance and requires a strictly negative rational residual bound.

Numerical reproduction for the first sweep uses `OPENBLAS_NUM_THREADS=1 python -B margin_solve.py 279 m01 5 8 6 7` with NumPy, SciPy and an SDP-enabled Clarabel installed. Run from this directory. All exact replay inputs remain usable independently of the optimizer. The stronger mixed pass is `./deepen.sh`, which runs at most one numerical solver at a time and skips existing duals.

## Continuous mixed-ray PSD constraints

The model suffix `_c` uses two extra symmetric positive-semidefinite blocks at each known ray point. For w/D on facet p, D=a_p·w>0, write H=3w_p, s for the vector of selected slacks, d=s(w/D), m=E_p s, M=E_p ssᵀ. The facet inequality for any real vector c is

    8cᵀMc + 2(cᵀd)(cᵀm) ≥ (cᵀd)² + 9(cᵀm)².

This follows from coning the facet edges to w/D, applying the affine scalar triangle identity and averaging. Multiplying by HD and using the Schur complement gives the matrix with leading block HD(8M+dmᵀ+mdᵀ), last two diagonal entries HD and 9HD, cross columns −HD d and −9HD m, and zero corner cross term. All its entries are linear in the lifted Gram variables. This includes every mixed direction and every tangent location in one small block.

For the volume covariance block write e_i=a_i·w and T=Σ_k H_k E_k ssᵀ. The leading block is 3D(T−3·11ᵀ), the final column is e, and the last diagonal entry D. Positive semidefiniteness follows from T−3·11ᵀ=5 Cov_P(s) and the pyramid covariance lower bound Cov_P(y) ≥ (w/D)(w/D)ᵀ/15. Both new blocks support nonnegative integer-vector quadratic cuts, recorded as type 5 and reconstructed in `continuous_cones.py`.
