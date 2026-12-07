# Covariance of nonnegative affine functions

Let μ be a compactly supported log-concave probability measure in a finite-dimensional real space and let f,g be affine functions nonnegative on its support. Then

    E[fg] ≥ (2/3) E[f] E[g].

The constant is sharp on a uniform interval with f(x)=x and g(x)=1−x. The proof below derives the one-dimensional reduction explicitly, including the equality constraint on the two means. It applies in particular to uniform measure on a convex polytope, which is log-concave by Brunn–Minkowski.

## The scalar interval estimate

For any log-concave probability on [0,1], writing u=E[X],

    3 Var(X) ≤ u(1−u).

First suppose the measure has a log-concave density p. If 0<u<1, the truncated exponential q(x)=c exp(2tx) on [0,1] has the same mean for a unique t: its mean increases continuously from zero to one as t ranges over the reals (its derivative is twice its positive variance). Because log(p/q) is concave wherever p>0 and p can be extended by zero, the set where p≥q is an interval. Equal mass and equal first moment imply either the densities agree almost everywhere, or p−q has signs minus, plus, minus with endpoints a≤b of the middle interval. Indeed a single change of sign with zero integral forces a nonzero first moment unless the difference vanishes. Consequently (x−a)(x−b)(p−q)≤0. Integrating cancels the constant and linear terms, proving that p has no larger variance than q.

For q and t≠0, its mean is 1/2+(coth t−1/t)/2 and its variance is (1/t²−1/sinh²t)/4. Substitution reduces the desired inequality, after multiplication by a positive factor, to

    t² + (t/2) sinh(2t) − cosh(2t) + 1 ≥ 0.

The constant and quadratic coefficients cancel. For degree 2n with n≥2 the coefficient is 2^(2n)(n/2−1)/(2n)!, which is nonnegative. The uniform law at t=0 gives equality.

The density assumption can be removed directly. Convolve the measure with uniform probability on [−ε,ε]. Its density x↦μ([x−ε,x+ε])/(2ε) is log-concave by the defining log-concavity inequality applied to two translated intervals. It is supported on [−ε,1+ε]. Rescale this interval to [0,1], apply the density result, and send ε↓0. The means and variances converge. At u=0 or 1 the original variable is constant.

On any one-dimensional compact convex support use affine coordinates X∈[0,1]. Let f,g have the same mean m and write f=m+A(X−u), g=m+B(X−u). Nonnegativity at both endpoints gives A,B∈[−m/(1−u),m/u] when 0<u<1. Thus AB≥−m²/[u(1−u)], and the interval estimate shows E[fg]=m²+AB Var(X)≥2m²/3. The conclusion for a point mass follows directly.

## Dimension reduction preserving equal means

If either original mean vanishes, nonnegativity settles the result. Otherwise normalize both means to one. If the theorem failed there would be a δ>0 with

    E[f−g]=0,        E[b]≤−δ,        b=fg−(4/3)f+2/3.

An equal-means probability on a line cannot satisfy this, because its common mean m would give E[b]≥(2/3)(m−1)². We reduce any alleged example to such a probability while preserving both displayed conditions.

Work in the affine span of the support. In dimension d≥2 there is a hyperplane simultaneously bisecting μ and the positive measure (f−g+M)μ, where M>max|f−g|. Here is a direct two-measure bisection argument. A nonconstant linear projection of a log-concave probability has interval support and no atoms. To see the latter, an atom of mass p together with a positive-mass compact interval separated from it would give infinitely many disjoint homothetic copies of this interval approaching the atom, with masses bounded below by p^(1−t) μ(I)^t→p. A geometric sequence of t chosen small enough makes the copies disjoint. Each projected interval inside the support has positive mass, so the median is unique. For unit normals it varies continuously, by compactness, continuity of the projections, and the absence of hyperplane mass. Along a circle of normals in a two-dimensional subspace, the excess of the second measure on one side of the first measure's median is continuous and switches sign at opposite normals. An intermediate normal bisects both. The projections are log-concave because linear images preserve the defining inequality (apply it to preimages intersected with the compact support).

Both closed halves have zero integral of f−g. Choose one whose conditional b-mean is ≤−δ, since the original mean is the average of the two. Iterate, always restricting and renormalizing. Restriction to a convex set preserves log-concavity. This gives nested convex compacts K_j with μ(K_j)=2^(−j). A weak subsequential limit of the conditional probabilities exists on the original compact support; it lies on the intersection of the K_j and preserves both mean conditions by continuity. The intersection has lower affine dimension: a full-dimensional convex subset of the support would contain an open ball with positive μ-mass, whereas the intersection has μ-mass zero. The limiting measure is also log-concave. For completeness, for compact A,B apply the log-concavity inequality to closed ε-neighborhoods. The lower limits of their masses are ≥ the limiting masses of A,B by the open-neighborhood inequality for weak convergence. The Minkowski combination of the neighborhoods lies inside the closed ε-neighborhood of (1−t)A+tB; its upper limiting mass is bounded by the mass of that closed neighborhood. Let ε decrease to zero. This proves the defining log-concavity inequality for the limit.

Restart in the lower-dimensional affine span, with the same f,g,b and the same δ. Finitely many reductions reach a point or a line, a contradiction. This argument uses neither exact equality localization as an unproved assumption nor any absolute continuity of intermediate weak limits.

## Bounds for the facet-moment model

For centroid-centered normalized slacks s_i=1−a_i·x, each mean is one. Hence C_ki=Cov(a_k·x,a_i·x)=E[s_ks_i]−1 ≥ −1/3. In the normalization T_ki=Σ_l H_l E_l[s_ks_i]=3+5C_ki, this means **T_ki≥4/3**, including for mixed indices.

For a direct first-moment implication, form the four-dimensional convex body Q={(x,t): x∈P, 0≤t≤s_i(x)}. Its volume equals Vol(P). Its x-centroid is E[xs_i(x)]=−Σa_i. Above facet k the vertical wall has three-dimensional measure |F_k|E_k[s_i] by Fubini in an orthonormal wall coordinate system. Its distance from the four-dimensional centroid is (1+C_ki)/|a_k|. Thus its pyramid volume fraction there is S_ki(1+C_ki)/4, with S_ki=H_k E_k[s_i] and H_k=|F_k|/(|a_k|Vol(P)). A zero-volume wall, including i=k, contributes zero. Every facet pyramid from the centroid of a uniform d-dimensional convex body has fraction at most 1/(d+1). Indeed the remaining volume fraction after cutting a depth t from that facet, normalized so the centroid has depth 1, has concave d-th root by Brunn–Minkowski, with right derivative at 0 equal to the negative of the centroid pyramid fraction. Integrating its tangent-line upper bound to the d-th power and using mean depth one gives the stated fraction cap. Therefore S_ki(1+C_ki)≤4/5, and **S_ki≤6/5**, universally. Equivalently every barycentric weight S_ki/3 for −a_i/3 is at most 2/5.

For a moment lift with selected slacks, add the scalar positive factors 6X−5S_ki and 3 Σ_l T_lki−4X in the existing scaled-block convention. Only introduce the latter for represented mixed terms. These factors can multiply each valid Gram inequality and define positive semidefinite blocks. The distinct products of S and C are not needed to apply these linear consequences.
