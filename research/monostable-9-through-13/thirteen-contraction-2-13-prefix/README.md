# Reshetov contraction (2, 13) under all invertible affine maps

Every homogeneous solid on the closed parameter interval [0,1/16] has at least two strictly stable facets after every invertible affine transformation. The replay checks 2 intervals, 26 interval/root cases and 10,489 interval-specific circuit supports. Facet labels follow the zero-based published plane list.

Run `python -IBS replay.py` from this directory to verify the frozen proof.

## Interval checks

The contraction point travels affinely in polar coordinates. For each possible supporting triangle, every oriented tetrahedron determinant is affine in that parameter. Intersecting the exact one-dimensional sign constraints identifies all triples that could support the hull anywhere in the interval. Their pairs include every actual facet neighbor throughout the interval, including at changes in the face lattice. Degenerate triangles can add redundant branches.

Each interval is split into four panels for the volume centroid enclosure. The exact endpoint-solid intersection and union bound the centroid throughout each panel. Interval arithmetic bounds the rescaled centered polar points. For an alleged blocker from pᵢ to pⱼ, the two necessary rows encode pᵢᵀQ(pⱼ−pᵢ) ≥ 0 and (pⱼ+pᵢ)ᵀQ(pⱼ−pᵢ) > 0. Each row is divided by a positive scale before combining its four panel bounds. The positive semidefinite inequality 2|Qᵢⱼ| ≤ Qᵢᵢ+Qⱼⱼ gives a separate rounding allowance for each diagonal coefficient. A strictly positive surplus makes the relaxed inequality strict even for a tied original blocker. The existing branch verifier checks the cycles and positive linear dependencies exactly.

## Rational witness recovery

At an unresolved interval, the generator reconstructs the actual midpoint solid with an exact volume centroid. It rationalizes the proposed metric and solves a midpoint linear program for the proposed blocker assignment with positive definiteness cuts. It also tries the best blockers under the proposed metric. Before declaring a witness, the recovery routine constructs an integer polar transformation by approximating a Cholesky factor, recomputes its exact metric, checks that the map is invertible, and verifies every face gap with rational arithmetic. The inverse transpose gives a rational transformation of the primal solid. A midpoint fit can miss other blocker assignments. Failed fits lead to subdivision and carry no exclusion claim.

## Reusing the generator

Run `OPENBLAS_NUM_THREADS=1 python generate.py 9 10 --step 1/16` to reconstruct this run. Substitute any other pair from the original polar edge list to change the target. The default run directory is `runs/i-j` beneath the generator. Existing roots are replayed before continuing. Use `--start 1` to continue from the opposite endpoint, `--end` to set a rational stopping parameter, and `--output` to keep scratch checkpoints elsewhere. Generation uses SciPy and NumPy. Verification and the 14-face witness positive control use the Python standard library. Run `python -IBS witness.py` for that control.
