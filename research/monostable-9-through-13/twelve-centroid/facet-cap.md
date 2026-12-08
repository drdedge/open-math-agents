# A first-moment face cap in dimension three

Let P be a three-dimensional convex polytope with uniform volume probability, and let F be a facet. Normalize its inward affine depth h≥0 to vanish on F and have E h=1. For any affine f≥0 with E f=1,

    lim_{ε↓0} E[f 1_{h≤ε}]/ε ≤ 10/9.

When h=s_k and f=s_i, parallel slicing gives the left side S_ki=|F| E_F f/(|a_k| Vol(P)) in the standard normalization: the parallel cross sections and their integrals of a continuous affine function tend to their facet values from the interior. Thus **S_ki≤10/9 and μ_ki=S_ki/3≤10/27**. The argument does not use the earlier affine covariance bound.

## Reduction to one-dimensional measures

Uniform volume on P is 1/3-concave as a measure: μ((1−t)A+tB)^(1/3)≥(1−t)μ(A)^(1/3)+tμ(B)^(1/3) for positive-mass compact subsets of its support, by Brunn–Minkowski. This inequality is preserved by restriction to a convex set and renormalization, by affine projection, and by weak limits with common compact support. For the last assertion, replace each positive-mass compact by closed ε-neighborhoods, use the open-neighborhood lower bound and closed-neighborhood upper bound for weak convergence, then let ε decrease to zero. These measures are in particular log-concave.

Suppose the asserted facet bound fails. For a sequence ε↓0 there is a fixed c>10/9 with the bulk expectation of b=f 1_{h≤ε}−c ε f positive. For each ε separately, apply the simultaneous bisection and dimension-reduction proof of covariance.md to the equality E(h−1)=0 and the positive expectation of b. More explicitly, bisect the current probability and the positive density h+M with respect to it (M>0); both halves keep mean h equal to one. Choose a half with conditional b-mean at least its previous value, and iterate to a weak limit in lower dimension. The upper semicontinuity of b on the compact support, since f≥0 and {h≤ε} is closed, guarantees that the limiting mean is still at least its initial strictly positive value. Repeat until the support is a point or an interval. Point support or constant h would give h=1 and contradict positive b for ε<1. All resulting interval measures retain 1/3-concavity under the affine coordinate h.

A nondegenerate 1/3-concave measure on an interval has a density p whose square root is concave. Here are details of this standard relation. There are no atoms by the separated-interval proof in covariance.md. Smoothing by uniform probability on [−η,η] gives a density p_η whose cube root is concave on its support, directly from the translated interval inequality. These densities are uniformly bounded for small η: the cube root lies above the tent joining its maximum to zero at the two endpoints, giving max p_η≤4/(length of support). On compact subintervals of the interior the bounded concave cube roots are equicontinuous. A subsequence yields a continuous positive density p inside the support, by weak convergence and the absence of endpoint atoms. For interior x,y,z=(1−t)x+ty, use intervals of lengths ηA,ηB at x,y in the concavity inequality. Divide by η^(1/3) and pass to the limit. Choosing A=√p(x), B=√p(y) yields √p(z)≥(1−t)√p(x)+t√p(y). At an endpoint use the one-sided interior limit.

## The lower endpoint density

Normalize the interval to [0,1], let U be its affine coordinate and m=EU. Then 1/4≤m≤3/4. Indeed compare √p to √3(1−U); their difference is concave and is nonnegative at the right-hand endpoint. So p−3(1−U)² changes sign at most once, from minus to plus. Equal masses give m≥1/4, with equality only for that comparison density. Reflecting proves the other endpoint.

Choose an affine-square density q_r(U)=3(1−U+rU)²/(1+r+r²), 0≤r≤∞, with this same mean. Its mean varies continuously from 1/4 to 3/4. Since √p−√q_r is concave, p(0+)>q_r(0) would force a single change of sign from plus to minus and therefore a strictly smaller mean than q_r. Thus p(0+)≤q_r(0). For m=1/4 or 3/4 use the endpoint equality cases. A nonnegative affine function f on [0,1] obeys f(0)/Ef≤1/(1−m) by interpolation of its endpoint values. A direct computation gives

    m q_r(0)/(1−m)
       = 3(1+2r+3r²)/[(1+r+r²)(3+2r+r²)] < 10/9.

The last inequality is equivalent to P(r)=10r⁴+30r³−21r²−4r+3>0. With t=r−1/2≥0 it is 10t⁴+50t³+39t²+5t/2+1/8>0. With t=1/2−r∈[0,1/2], it is at least 14t²−5t/2+1/8>0, as the discriminant is negative.

## Passing the slab estimate to the endpoint

The needles may vary with ε, so the preceding endpoint estimate alone is insufficient. Write h=l+(u−l)U on the chosen needle. Its mean one and positive slab integral imply 0≤l≤ε and u≥1. The slab corresponds to U≤d=(ε−l)/(u−l)≤ε/(1−ε). Divide f by its strictly positive needle mean and denote the resulting affine function by g. Both endpoint values and its absolute slope are at most four, since g≥0 and m,1−m≥1/4.

The square-root-concave needle densities p_ε on [0,1] have supremum at most three, by the tent integral bound with exponent two. Their square roots have a subsequence converging locally uniformly on (0,1) to √p. Bounded convergence gives unit mass and convergence of the means to m. The endpoint values and slopes of g are bounded, so take a further subsequence converging uniformly to an affine g with E_p g=1. For any x_ε in [0,d] with p_ε(x_ε)→L, concavity gives, for each fixed x∈(0,1),

    √p_ε(x) ≥ √p_ε(x_ε) (1−x)/(1−x_ε).

Therefore √p(0+)≥√L by first passing to the subsequential limit and then letting x decrease to zero. This controls even maximizers of p_ε in the shrinking slab. Finally 1/(u−l)=m_ε/(1−l)→m. Hence

    limsup E[g 1_{h≤ε}]/ε
       ≤ m g(0) p(0+) ≤ m q_r(0)/(1−m) ≤ 10/9,

contradicting the strict lower bound c on every chosen needle. This proves the asserted face cap.

## The sharp constant

In fact the exact universal upper constant is the maximum of the displayed rational function of r. It is attained by a square frustum with 0≤U≤1 and horizontal square side length proportional to 1−U+rU, taking h=U/m and f=(1−U)/(1−m). The U-density of its uniform volume is exactly q_r, and taking the bottom facet U=0 realizes m q_r(0)/(1−m). Both h and f are normalized polytope facet slacks. The derivative of the rational function has the sign of minus

    6r⁵+15r⁴+16r³+6r²−6r−1.

The polynomial is negative at zero, positive at one, and has exactly one positive root by Descartes' rule of signs. This gives an algebraic description of the sharp constant (approximately 1.109791). The rational upper bound 10/9 avoids numerical constants in the tree tests.
