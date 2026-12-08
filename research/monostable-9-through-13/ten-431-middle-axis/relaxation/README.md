# An unbounded trial covariance on tree 431

For every 0<t≤1/1000 there exist ten exposed three-dimensional normals with strict blocker tree 431, one strictly positive centered mass assignment, ten stationary capped source rows, and a trial covariance of condition number 20/(29t²). In particular the condition number is unbounded under the constraints verified below. The associated normals already have a physical exclusion from their central section. [Central-section proof](../../ten-section-neighborhoods/README.md)

Take the [archived planar coordinates](../../ten-all-source/planar-data/431.json) divided by 10⁸ and append t times the third-coordinate list

    (0, 0, 0, 0, 3/10, 0, 0, 0, 1, −1).

At t=0 and t=1/1000 the selected parent inequalities, the comparisons with alternative parents, and the exclusion of blockers in earlier layers all hold strictly. Every difference of dot products is affine in t², proving these signs for the whole interval. At the positive endpoint the checker verifies affine dimension three and exposure of all ten normals. Invertible diagonal scaling preserves both for all positive t.

The rational weights satisfy

    ΣHⱼ = 1,       ΣHⱼaⱼ = 0,       0 < Hⱼ < 1/4,
    ΣₖMᵢₖ = 1,     ΣₖMᵢₖaₖ = −aᵢ/3,    HᵀM = Hᵀ,
    Mᵢᵢ = 0,       0 < Mᵢₖ < min(10/27, 4Hₖ)   for i≠k.

The same weights work throughout the interval by linearity. These are assigned masses and transition weights.

At t=1 use S=diag(29/50,3/5,2/5). The checker computes the 16 vertices of K={x : aᵢ·x≤1} by testing every triple of planes. The body is bounded because its normals have full dimension and a positive dependence summing to zero. Each vertex y satisfies yᵀS⁻¹y<15, which by convexity holds throughout K and gives S⪰yyᵀ/15. All ten facet variances aᵢᵀSaᵢ lie strictly between 1/15 and 3/5. Every aᵢᵀSaⱼ exceeds −1/3, and (a₈−a₉)ᵀS(a₈−a₉)>8/5.

For parameter t, the normals transform by T=diag(1,1,t), the vertices by T⁻¹ and the matrix by Sₜ=T⁻¹ST⁻¹. All these checks are invariant, while the largest eigenvalue becomes 2/(5t²) and the smallest is 29/50. Thus the vertex and facet bounds together with the grouped sibling variance lower bound, rank, exposure and stationary source constraints permit arbitrarily large trial anisotropy. Equating this matrix and these weights with physical volume and facet integrals would impose further constraints.

Run `python -IB replay.py` here with the neighboring research packages in place. [Verified output](REPLAY.txt)
