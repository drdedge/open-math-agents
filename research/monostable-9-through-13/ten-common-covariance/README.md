# Common facet masses constrain the normal covariance

For a uniform three-dimensional polytope P with centroid zero, write a_j·x ≤ 1 for its facet inequalities, h_j for the volume fraction of the pyramid from zero to facet j, and c_j for that facet's area centroid. Put Q = ∑ h_j a_j a_jᵀ and let Σ be the volume covariance. Then

    15 Σ ⪰ Q⁻¹.

Indeed, draw a facet J with probabilities h_j and a uniform point Y on J. Direct radial integration gives E[YYᵀ] = 5Σ/3 because rY is uniform in P when the independent radius has density 3r² on [0,1]. The divergence theorem for the coordinate functions gives E[a_J Yᵀ] = I/3, since h_j = area(F_j)/(3 Vol(P) |a_j|). The expected block outer product of (a_J,Y) is positive semidefinite. Its Schur complement gives the stated inequality. The normals span three dimensions, so Q is positive definite. In fact the difference is positive definite: zero residual variance in a nonzero direction would make that coordinate constant on every facet, which would make all facet normals parallel.

Use the known normalized facet variance bound a_iᵀΣa_i ≤ 3/5 (see nine-moments/derivation.md in the main research checkpoint). Cauchy–Schwarz in the Q metric now yields the strict bound

    (w·a_i)² < 9 ∑_j h_j (w·a_j)²    for every nonzero w.

For an arbitrary linear probe b, replace 3/5 by any available upper bound on bᵀΣb. For fixed normals and probe w every resulting bound is linear in the shared masses.

Run `python -IB replay.py` to check the rational example using only the Python standard library. Its ten exposed normals, mass vector h and stationary flow h_i M_ij satisfy all ten capped barycentric source equations. The cap is simultaneously M_ij ≤ 10/27 and M_ij ≤ 4 h_j. Every h_j lies in (0,1/4]. For the vertical probe the proposed masses give 9 wᵀQw = 162/25 while (w·a_0)² = 9. The example separates these moment and flow constraints for a fixed mass assignment. It makes no claim that the normals have one stable facet or that their genuine cone masses equal h.
