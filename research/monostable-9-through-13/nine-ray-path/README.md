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
