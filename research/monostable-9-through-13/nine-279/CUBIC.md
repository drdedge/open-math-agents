# Cubic diagonal facet moments

For a chosen slack s=1−a_h·y, introduce Z_k=H_k E_k(s³)/4, zero if k=h. Its range is [0,12] since H_k≤3/4 and s≤4. Thus the unchanged twelve-times-residual verifier remains applicable.

For all differentiable f the divergence theorem gives Σ_k H_k E_k(f)a_k=E_P ∇f. Since E_P(s²)=(2+Σ_k T_k)/5, the choice f=s³ yields

    20 Σ_k Z_k a_k + 3(2+Σ_k T_k)a_h = 0.

Contract with each a_i. The scalar localizing inequalities are Z_k≥0, T_k−Z_k≥0 and the facet expectations of s(s−v)² and (4−s)(s−v)² are nonnegative. The code uses v=1,2,3. Each scalar nonnegative expression can multiply the polar Gram matrix and all admissible scalar Gram inequalities.

To calculate the total Z, apply the divergence theorem to the vector field y s³ on the primal body. One obtains 4Σ Z_k = 6 E_P s³−3 E_P s². The survival function of s has mean integral one and crosses the survival function (1−t/4)_+³ at most once, from above to below, as in the second-moment cap proof. Integrating with increasing weight 3t² therefore gives E_P s³ ≤ ∫₀⁴ 3t²(1−t/4)³ dt = 16/5. This yields 20Σ Z_k +3Σ T_k ≤90. The inequality E_P s³ ≥ 2b E_P s² − b² follows by averaging s(s−b)² and using E_P s=1; the checker includes b=1,5/4,3/2.

On a facet p, choose the ray point v=w/D, d=s(v), and cone the boundary edges to v. Select an edge with probability proportional to its triangle area, then a uniform point Y on it. A uniform point of the facet is v+U(Y−v), with U independent of Y and density 2u on [0,1]. Integration by parts gives, for n≥1,

    2 E[s(Y)^n] = (n+2) E_p[s^n] − n d E_p[s^(n−1)].

Consequently the right sides for n=0,1,2,3, scaled by H_p D, are linear forms b_0,b_1,b_2,b_3 in the lifted variables. The matrices with entries (b1,b2;b2,b3) and (4b0−b1,4b1−b2;4b1−b2,4b2−b3) are positive semidefinite: they integrate [1,s(Y)] times its transpose with nonnegative weights s(Y) and 4−s(Y). Their rational quadratic forms are type-5 rows in `continuous_cones.py`. The code selects these constraints and the ordinary continuous ray blocks with suffix `_t`.
