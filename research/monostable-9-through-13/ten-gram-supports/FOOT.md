# Shared facet-foot inequalities in physical Gram blocks

Write H_k for three times the cone-volume fraction on facet k and S_ki for H_k times its mean affine slack 1−a_i·x. Let X_ab=a_a·a_b with X00=1. The unknown Gram matrices include X, H_k X, and S_ki X. The facet/cone identities give sum H=3, sum_k S_ki=3, sum H_k a_k=0, and sum S_ki a_k=−a_i. These hold after contraction with every available normal. Each normalized mass is bounded by H≤3/4 and S≤10/9, the latter using the first-wall theorem; 0≤S≤4H follows from the geometric slack range. The factor 48−25H−25S is nonnegative already by the separate caps. Each scalar nonnegative factor times X is positive semidefinite and inherits all valid root-conditioned Gram inequalities. If a face has a unique possible blocking neighbor, the two faces meet. Triangulating either facet about a common point then gives E s≤8/3 for the opposite facet's slack, so 8H−3S is nonnegative.

For a ray w whose positive support is attained at facet k, D=w·a_k>0 and y=w/D lies in k. Triangulate the planar facet about y. Since the vertex average is the mean on any triangle and the slack values belong to [0,4], the mean slack lies between s_i(y)/3 and (8+s_i(y))/3. Therefore

    (3S_ki−H_k)D + H_k (w·a_i) ≥ 0,
    (9H_k−3S_ki)D − H_k (w·a_i) ≥ 0.

These rows are linear in entries of the physical Gram blocks. Every branch has rays a0 (supported by 0), −a0 (supported by j), and a_i whenever all same-level or deeper nodes are its descendants (supported by the designated parent). The latter follows from the shortest/maximum-parent choice and norm monotonicity below i. In the optional foot_ray_block model, additional two-normal rays are included only when rigorous Gram intervals and known projection comparisons establish every support comparison.

A certificate adds signed exact equalities, nonnegative multiples of the scalar inequalities, and integer positive-definite matrices applied to the positive-semidefinite Gram blocks. The remaining coefficient vector contradicts X00=1 using the uniform 10/9 bound on all other coordinates. Every integer matrix is verified by fraction-free elimination. For the foot_ray_block variant the coefficient residual is bounded using replayed rational coordinate intervals, the exact sums, and the separate mass caps.
