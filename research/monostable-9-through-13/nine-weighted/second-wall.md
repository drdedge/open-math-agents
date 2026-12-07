# Sharp wall bound for products of nonnegative affine functions

In the setup of facet-cap.md, let f₁,…,f_d be nonnegative affine functions with positive product mean in the body. Then the sharp dimension-three constant in

    H_k E_{F_k}[f₁⋯f_d] ≤ C_d E_P[f₁⋯f_d]

is the maximum over r≥0 of m_r q_r(0)/E_{q_r}[(1−U)^d], where q_r(U)=3(1−U+rU)²/(1+r+r²) and m_r is its mean. This includes d=1 from facet-cap.md. For d=2 the sharp constant is approximately 1.542931.

Use exactly the bisection argument of facet-cap.md with b=(product of the f's)(1_{h≤ε}−cε) and with the mean of h preserved. On each unit-interval needle let p be the square-root-concave density. The key comparison can be strengthened by matching the endpoint, not the mean. As 0≤p(0+)≤3, choose r∈[0,∞] so p(0+)=q_r(0). The concave function √p−√q_r is zero at zero. Its positive set, if nonempty, starts at zero, since the ratios of its values to U are nonincreasing for U>0. Equal integrals therefore imply that p−q_r has signs plus, then minus, allowing intervals of equality. Thus p is stochastically no larger than q_r. In particular m_p≤m_r, and E_p[(1−U)^d]≥E_{q_r}[(1−U)^d]. The case p(0+)=0 gives zero endpoint contribution directly.

Write f_l(U)=a_l(1−U)+b_l U, with a_l,b_l≥0. Their product is pointwise at least (∏a_l)(1−U)^d. The normalized lower-end contribution is consequently at most

    m_p p(0+) (∏a_l)/E_p[∏f_l] ≤ m_r q_r(0)/E_{q_r}[(1−U)^d].

To justify the shrinking-slab limit for products, normalize each affine factor separately to have needle mean one. Its endpoint values and absolute slope are then ≤4 as in facet-cap.md. Pass to a common subsequence for those finitely many affine functions and √p; their means remain one, so none is identically zero. The limiting product has positive integral because p is positive and every nonzero nonnegative affine factor is strictly positive in the open interval. Uniform boundedness and convergence on interior compacts preserve these product integrals. The same endpoint argument as in facet-cap.md then applies. Sharpness follows from the square frustum examples there with all factors proportional to 1−U.

For two factors a direct integral gives E_{q_r}[(1−U)²]=(6+3r+r²)/(10(1+r+r²)). Hence the sharp maximum equals

    max_{r≥0} 15(1+2r+3r²)/[2(1+r+r²)(6+3r+r²)].

The derivative changes from positive to negative where 2r³+2r²+2r−3=0, which has a unique positive root. A rational upper bound is 31/20: after a positive multiplication the difference is P(r)=31r⁴+124r³−140r²−21r+36. At r=7/10+t its coefficients in descending powers of t are 31, 1054/5, 10577/50, 1953/250 and 26751/10000. They are all positive for t≥0. For −7/10≤t≤0, put u=−t; discard the nonnegative quartic term and combine the quadratic and cubic to bound P below by 63u²−8u+2>0 (negative discriminant). This proves the bound without numeric root-finding.

With T_{kij}=H_k E_{F_k}[s_i s_j] and M_ij=Σ_k T_{kij}=5 E_P[s_i s_j]−2, the new scalar PSD factor is **31(M_ij+2X)−100T_{kij}** in the scaled Gram notation, independently for every facet and every represented pair. For general represented nonnegative affine functions f,g, replace 2X by 2(E f)(E g)X and use the corresponding facet and aggregate product moments. This includes slack complements.
