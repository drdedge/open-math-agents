# Signed affine-square facet bound

Let P be a full-dimensional convex polytope in three dimensions, let h be a nonnegative affine coordinate vanishing on the selected facet and normalized by E_P h=1, and let f be an arbitrary real affine function. Then

    lim_{ε↓0} ε^{-1} E_P[f² 1_{h<ε}] ≤ (21/10) E_P f².

For the usual facet slack h=s_k the left hand side is H_k E_F f², by parallel sections and continuity. Signed f is allowed.

## Localization theorem used

The Lebesgue localization lemma of R. Kannan, L. Lovász and M. Simonovits, “Isoperimetric problems for convex bodies and a localization lemma”, Discrete & Computational Geometry 13 (1995), 541–559, states the following two-function form. For lower semicontinuous integrable functions g_1,g_2 on R^d of strictly positive Lebesgue integrals, there exist points a,b and a nonnegative affine function ℓ on [0,1] such that both integrals of g_j((1−u)a+ub) ℓ(u)^(d−1) over [0,1] are strictly positive. The dimension-three exponent is two. On a compact convex body use zero extensions outside, with nonpositive values on the boundary chosen as the minima of zero and the inside lower limits; this preserves lower semicontinuity and Lebesgue integrals. Any successful segment meets the interior. Restrict it to the interval within the body, dropping only zero contributions and possibly nonpositive boundary terms, then reparametrize affinely.

Suppose the bound fails along ε↓0 for a fixed c>21/10. At fixed ε put ψ=f²(1_{h<ε}−c ε). This is lower semicontinuous and has positive integral. Choose 0<δ<E_P ψ. Apply the lemma to ψ−δ±n(h−1) for n→∞. On the normalized resulting needle, |E(h−1)|≤max|ψ−δ|/n and E ψ≥δ. Endpoints lie in compact P, and after scaling ℓ by its nonzero largest endpoint value the nonnegative affine functions ℓ lie in a compact family. Thus a subsequence converges, with the normalized needle measures converging weakly. Using the larger closed slab to pass the upper limit retains E[f²(1_{h≤ε}−c ε)]≥δ. The limiting h-mean is one. Its h-coordinate cannot be constant, including a point needle, since it would equal one and the slab would then contribute zero. Thus we have a true interval needle whose h-coordinate has mean one and whose closed slab violates the proposed ratio.

Write h=l+(v−l)U on the needle, with 0≤l≤ε, v≥1, 0≤U≤1 and m=EU, so 1/(v−l)=m/(1−l). Its density is q_r=3(1−U+rU)²/(1+r+r²), including the endpoint case r=∞ by continuity. Along a subsequence the densities converge uniformly, since the normalized nonnegative affine endpoint pairs form a compact family. Normalize f to have E_q f²=1. These affine functions have bounded coefficients: all q_r have variance bounded away from zero by compactness, and |E_q f|≤1. Take a further uniformly converging subsequence. The positive slab extends to U≤(ε−l)/(v−l), tending to zero. Dividing the integrals by ε and taking the upper limit gives at most m q_r(0) f(0)² in the limit, with E_q f²=1.

## Exact scalar calculation

For f=b+aU, minimizing E_q f² over a for fixed b gives f(0)²/E_q f²≤m₂/(m₂−m²), where

    m=(1+2r+3r²)/(4(1+r+r²)),
    m₂=(1+3r+6r²)/(10(1+r+r²)).

The largest endpoint contribution for this r is

    2(3r²+2r+1)(6r²+3r+1) / [(r²+r+1)(r⁴+4r³+10r²+4r+1)].

Its bound by 21/10 is equivalent, after positive multiplication, to

    P(r)=21r⁶+105r⁵−45r⁴−42r³+15r²+5r+1≥0.

For r∈[a,b], substitute r=(a+b t)/(1+t), t≥0. In descending powers of t the coefficients of (1+t)⁶ P(r) are

* [0,1/2]: 179/64, 493/32, 703/16, 219/4, 125/4, 17/2, 1.
* [1/2,1]: 60, 170, 196, 128, 923/16, 581/32, 179/64.

For r=1+t the coefficients are 21, 231, 795, 1248, 984, 380, 60. They are strictly positive on all three ranges. This contradicts c>21/10 and proves the facet inequality.

## Matrix used by the checker

Let V be the matrix of 1 and the selected affine slacks. Write B_k=H_k E_F[V Vᵀ] for the matrix of facet moments. Every coordinate has volume mean one and 5 E_P[V Vᵀ]=∑B_k+2 J, where J is the all-ones matrix. Applying the signed inequality to each scalar direction proves 21(∑B_k+2J)−50 B_k is positive semidefinite. Its Kronecker product with the physical Gram matrix is positive semidefinite. The checker regenerates each tested integer rank-one quadratic form of this matrix. No floating-point direction is trusted in replay.

The lower-semicontinuous two-function formulation and exponent d−1 can also be checked in Amit Rajaraman's convex geometry notes, subsection “Localization Lemma”, in the versioned source <https://github.com/amitrajaraman/notes/blob/59ab7d1fbe5cbe15799f28a4d779c2b2b7f0774b/convex-geometry/algo.tex>. The standard-library script signed_wall_21_check.py verifies all three polynomial charts.
