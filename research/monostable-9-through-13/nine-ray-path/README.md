# Nine-face path ray relaxation

The blocker tree is the unbranched chain with parents 0 through 7. Index 0 is its root; branch j means that face j minimizes the root dot product. The basis is adapted from the eight-face ray certificate. For each selected slack it uses the first and second diagonal facet moments, products of positive moment factors with Gram inequalities, and positive semidefinite blocks. Each child ray exposes its parent. The root ray and the negative root ray supply additional probes. The latter yields the covariance tangent at support 1/3. The ray tangent grid contains all 25 integer pairs from 0 to 4.

## Exact feasible points

With slacks 0 and 1, branches 5, 6, 7 and 8 admit rational lifted points. Run the following in this directory with ordinary Python, without optimization flags.

    for f in barrier-*.json.gz; do python check.py "$f"; done
    python continuous.py barrier-*.json.gz

The first command regenerates the basis and checks equality, sign, normalization and positive definiteness using integers. The second evaluates the real minimum of each ray tangent quadratic. Branches 5, 6 and 7 pass every real tangent. The branch 8 point passes the finite grid and fails four continuously minimized inequalities.

Each displayed Gram matrix has rank nine. A physical configuration in three dimensions requires rank at most three. The moment blocks in a physical configuration are scalar multiples of the same Gram matrix. The relaxation treats them as separate matrices. Diagonal moments omit mixed slack products. Another stronger constraint comes from the 18 by 18 positive semidefinite block with rows (H,S) and (S,T), since it is the tensor product of the scalar moment matrix with the true Gram matrix. These points certify feasibility only for their stated model.

## Exact exclusions

Run `python dual_check.py dual-*.json.gz` to replay saved exclusions. Every dual term cites an equality, a nonnegative inequality, or an integer quadratic form of an admissible positive semidefinite block. Each accumulated coefficient beyond the normalized root has a physical variable bounded in absolute value by 12. Therefore strict negativity of the root coefficient plus twelve times the absolute residual sum certifies a contradiction.

`basis.py`, `moment_base.py`, and `rules.py` contain the defining rows. Numerical discovery via `solve.py` uses NumPy, SciPy and Clarabel. The exact verifiers use the Python standard library.

With three diagonal slacks (0, 1, 2), the exact dual certificates cover root-minimizer branches 0, 1, 2, 3, 4, and 8. Adding slack 3 and the two-by-two facet-moment block tensored with the Gram matrix excludes branch 7. Replay that certificate with `python dual_check.py local-dual-f0123-7.json.gz`. For branches 5 and 6, `local-barrier-f012-*.json.gz` demonstrates exact feasibility with three diagonal slacks and the strengthened blocks. Branch 6 passes all real ray tangents for this three-slack model.

An `a` model additionally uses exposed-apex covariance tangents. If v = w/D belongs to the solid, the pyramid decomposition gives covariance Σ ≥ vvᵀ/15. For slack direction a and e = a·w, the total second facet moment T obeys 3TD ≥ 9D + e²/D ≥ (9−t²)D + 2te. Each row is linear in the lifted coordinates. The tangent parameter t takes half-integer values from −3 to 1.

An `m` model also uses mixed second moments for all pairs of selected slacks. For each facet it imposes the tensor product of the full local moment matrix of the constant and chosen slacks with the Gram matrix. A `b` model adds a signed threshold on a specified sum of facet masses H. A certificate for one threshold side applies only to that side.

Both remaining root minimizers 5 and 6 have exact rational points for the finite-ray model with all nine *diagonal* slacks. Replay `python check.py barrier-f012345678-5.json.gz` and its branch-6 counterpart. Both also have exact points with four diagonal slacks, the lifted 18-by-18 moment blocks, and the exposed-apex covariance constraints (`local-barrier-a0123-*.json.gz`).

For root minimizer 6, `local-barrier-m056-6.json.gz` passes the full mixed moment model on slacks 0, 5, 6, including positive definiteness of each 27- or 36-dimensional local block. It is a barrier to that particular mixed relaxation. A true facet has affine dimension two, so the constant function and three slacks on the facet span a space of dimension at most three. Its physical scalar four-by-four moment matrix must therefore be singular. The relaxation permits positive definite blocks.
