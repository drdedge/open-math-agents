# A joint facet bound and the volume covariance on tree 431

A homogeneous ten-face candidate with blocker tree 431 must have volume covariance condition number greater than **14.53**. If leaf 4 ranks between the two terminal siblings 8 and 9 in the root projection, the lower bound is **18.17**. If it ranks above both, the bound is **23.36**. These restrictions hold across all 24 canonical full orders. Realizations with greater anisotropy remain open.

## Cutting two walls simultaneously

Take any centered three-dimensional convex polyhedron with normalized slacks sᵢ(x)=1−aᵢ·x, and let E denote uniform volume expectation. For a source h and a nonempty set J of distinct facets write

    M = Σ_{k∈J} Hₖ E_{Fₖ}[sₕ],     g(x)=min_{k∈J} sₖ(x),

where Hₖ is the volume fraction of the cone from zero to facet k and E_{Fₖ} is uniform facet expectation. Then

    M E[sₕ g] ≤ 4/15.

Indeed lift the body to the four-dimensional hypograph 0≤u≤sₕ(x). Its volume equals the original volume because E sₕ=1. The proportion above points with g(x)≥t is L(t)=E[sₕ 1_{g≥t}]. The corresponding convex subsets interpolate by Minkowski addition, since g is concave. Brunn–Minkowski implies L(t)^(1/4) is concave on its support. The right derivative of L at zero is −3M. Moving wall k to depth t removes a slab of weighted volume fraction 3tHₖ E_{Fₖ}sₕ+o(t). Slabs at two distinct nonparallel facets overlap in volume O(t²), as seen in the two independent slack coordinates and a bounded third coordinate. Distinct parallel supporting facets have disjoint thin slabs. Thus the derivatives add, including zero-area walls of the lift.

The tangent bound is L(t)≤max(0,1−3Mt/4)⁴. Integrating gives E[sₕ g]≤4/(15M) when M>0. The case M=0 is immediate.

## Terminal siblings

Normalize |a₀|=1, set h=0, J={8,9}, v=a₈−a₉, and denote the volume covariance by Σ. Write C=34657/100000. On tree 431, labels 4,8,9 have depth four and all others have depth at most three. The path cosine bound limits their negative root projections to cos(π/5)⁵<C and 1/4 respectively. The root-source weights μ₀ₖ=Hₖ E_{Fₖ}s₀ average the normals to −a₀/3 and are bounded by 10/27. Thus the total weight on the three leaves is strictly greater than (1/3−1/4)/(C−1/4), and M is strictly greater than this quantity minus 10/27. Call the latter number m=14270/28971. [Source weights and cap](../ten-physical-roots/README.md)

## Coning from the opposite root ray

Let qᵢ=−a₀·aᵢ, d=max qᵢ≤C and y=−a₀/d. All slacks are nonnegative at y and at least one is zero. Its root slack is δ=1+1/d. Cone the polyhedron to its facets from y. A uniform interior point is X=(1−R)y+RB, where the random point B is uniform on a randomly selected facet, the facet probabilities are their pyramid volume fractions from y, and R is independent with density 3r² on [0,1]. Thus EB=−y/3. Writing v=a₈−a₉ and Σ=E[XXᵀ], expansion gives E[(v·B)²]=(5/3)vᵀΣv. Indeed E(1−R)²=1/10, E[R(1−R)]=3/20 and ER²=3/5, so the two terms involving v·y cancel using EB=−y/3.

Put g=min(s₈,s₉), t=(s₈+s₉)/2 and σ²=vᵀΣv. Concavity gives g(X)≥(1−R)g(y)+Rg(B), and s₀(X)≥(1−R)δ. At the base, Et(B)=(4−t(y))/3 and E|v·B|≤√(5/3)σ. Therefore

    E[s₀g] ≥ (3δ/20)[ (2/3)g(y) + (4−t(y))/3 − √(5/3)σ/2 ].

Exchange the siblings to give q₈≥q₉=q. Then g(y)=1−q₈/d and t(y)=1−(q₈+q)/(2d). Since q₈≤d≤C, the sum of the first two terms in brackets is at least (7+q/C)/6.

For a quantitative mass bound let c=10/27, G=1/12−2c(C−1/4)>0. Each nonleaf contributes qᵢ≤1/4. The root identity gives

    1/3 ≤ 1/4 + 2c(C−1/4) + (M−c)(q−1/4).

Indeed q>1/4 by the three-leaf cap argument above. Allocate at most c to leaf 4 and at most c of the group mass M to leaf 8. Consequently M≥c+G/(q−1/4). Let T=16/[9(1+1/C)]. Combining the base-point bound with E[s₀g]≤4/(15M) gives

    √(5/3)σ/2 ≥ (7+q/C)/6 − T/[c+G/(q−1/4)].

The right side decreases with q throughout (1/4,C]. Its derivative is 1/(6C)−TG/[c(q−1/4)+G]², strictly negative even at C by the rational check. Taking q=C yields σ²≥(12/5)(4/3−T/m)²>0.3925, where m=c+G/(C−1/4). The inequalities involving C are strict for actual endpoints.

## Euclidean comparison and exact replay

The [depth ordering proof](../ten-431-projection/README.md) places the three leaves first in the root projection and strictly orders all different depths. Up to the sibling exchange, the leaf orders are 489, 849 and 894. For each order an integer combination of its Gram inequalities and the contrary distance hypothesis is negative definite. This gives |v|²<0.045, 0.036 and 0.028 respectively. The root variance a₀ᵀΣa₀ is at most 3/5. Comparing Rayleigh quotients in directions v and a₀ gives the condition-number bounds stated above. [Normalized facet variance bound](../ten-physical-roots/derivations/moments.md)

Run `python -IB replay.py` with standard Python 3. It verifies the cosine enclosure, grouped mass and derivative bounds, the three negative-definite integer combinations and the final rational comparisons. [Verified output](REPLAY.txt)
