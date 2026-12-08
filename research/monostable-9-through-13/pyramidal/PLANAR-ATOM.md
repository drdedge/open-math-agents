# A sharp edge bound for a polygon at its area centroid

Let Q be a convex polygon of positive area A, c its area centroid, and e an edge. Put τ = |e| dist(c,aff e)/(2A), the area fraction of the triangle from c to e. For every nonnegative affine f of area mean 1,

    τ mean_e f ≤ 4−2√3,                 τ ≤ 1/3.

Here and below, means use uniform measure on the indicated face. Both constants are sharp.

## Reduction to an interval

Let h be the inward depth from e divided by its value at c. Thus mean h=1. Parallel slicing and continuity of f give

    lim_{ε↓0} E[f 1_{h≤ε}]/ε = 2τ mean_e f.

Indeed the endpoints of a parallel slice at positive depth converge to the endpoints of e. Suppose the ratio on the left exceeds a fixed C along a sequence ε↓0. For each ε<1 let b=f 1_{h≤ε}−Cε f. Starting with Q, simultaneously bisect area and the integral of h. For completeness, for each oriented normal take the unique area-bisecting line perpendicular to it. Its position depends continuously on the direction, and reversing direction reverses the imbalance of the h-integrals, so some direction also bisects that integral. Each half retains mean h=1. Keep a closed half whose conditional mean b is at least the previous mean. The nested polygons have areas tending to zero, so their intersection is a segment or a point. A weak subsequential limit of their uniform probabilities is supported on that intersection. It has mean h=1 and strictly positive mean b by upper semicontinuity of b. Constant h on its support would force h=1 there and mean b≤0. Thus the intersection is a segment on which h is nonconstant.

On this segment the limiting probability has a concave density in coordinate h. To see this directly, project the uniform probabilities of the polygons onto h. Their densities are proportional to lengths of parallel sections, hence concave on their respective intervals by convexity. The intervals shrink to the h-range of the intersection, of positive length. A nonnegative concave probability density on an interval of length L is bounded by 2/L, by integration of the two chords from its maximum to the endpoints. The projected densities therefore have a uniform bound and are equicontinuous on compact subintervals of the limiting interior by concavity. A subsequence converges locally uniformly there, and bounded convergence recovers the limiting probability with no endpoint atoms. Since h is injective on the segment, f there is affine in h.

## Interval estimate and passage to the boundary

Rescale each interval to [0,1], writing h=l+(v−l)U and m=EU for its concave probability density p. Use one-sided limits at endpoints. Then 1/3≤m≤2/3. Indeed p−2(1−U) is concave and nonnegative at 1, so by equality of masses its sign goes from negative to positive unless the densities coincide. Its first moment is therefore nonnegative. Reflection gives the other inequality.

The affine probability density q_r=2(1−U+rU)/(1+r), with 0≤r≤∞ and the limiting interpretation at infinity, has mean (1+2r)/(3(1+r)), covering this entire range. Choose r matching m. Then p(0)≤q_r(0). Otherwise the concave difference starts positive, and equality of masses forces a crossing from positive to negative, contradicting equality of the first moments. Every nonnegative affine g of p-mean 1 satisfies g(0)≤1/(1−m) by endpoint interpolation.

The intervals can depend on ε. Positivity of mean b forces l≤ε, while mean h=1 gives v≥1. Normalize f on each segment to have mean 1, calling the result g. Its two endpoint values are bounded by 3 since m and 1−m are at least 1/3. Along a subsequence g converges uniformly and p converges locally uniformly in the interior, by the same concavity argument and the uniform bound 2. Denote the limits by g and p again. Bounded convergence preserves the normalization and the limiting mean m. Put d=(ε−l)/(v−l)≤ε/(1−ε). For any x_ε∈[0,d] and fixed x∈(0,1), concavity gives p_ε(x)≥p_ε(x_ε)(1−x)/(1−x_ε) for sufficiently small ε. Passing to the limit and then taking x↓0 shows limsup sup_[0,d] p_ε ≤ p(0). Since 1/(v−l)=m_ε/(1−l)→m, the limiting upper bound for the slab ratio on the segments is m p(0)g(0). This argument applies on any subsequence realizing the limsup. The selected segments all have slab ratio greater than C, so choosing C strictly above the universal interval bound is impossible.

Dividing by two yields

    τ mean_e f ≤ max_r m q_r(0)/(2(1−m))
               = max_r (1+2r)/((1+r)(2+r)) = 4−2√3.

The derivative has the sign of 1−2r−2r². A trapezoid of height 1, with width 1−U+rU at depth U, attains the bound at r=(√3−1)/2 when e is its bottom edge and f=(1−U)/(1−m). For f identically 1 the interval estimate gives τ≤max_r (1+2r)/(3(1+r)²)=1/3, attained by a triangle with r=0.

## Pyramid and general polytope formulas

For a solid P with volume centroid o, write s_i for the inward affine slack of facet i normalized by s_i(o)=1. Let w_k be the volume fraction of the cone from o to facet k and put μ_ik=w_k mean_k s_i, with the source indexed first. For a pyramid of base Q (index 0), apex a and lateral facets k over edges e_k, let σ_i be the planar slack of edge i normalized at c. Then

    w_0=1/4,       w_k=3τ_k/4,
    μ_00=0,        μ_i0=1/3                 (i lateral),
    μ_0k=τ_k,      μ_ik=(2/3)τ_k mean_{e_k} σ_i      (i,k lateral).

Indeed o=(3c+a)/4 by integration over parallel sections. The tetrahedron over the base triangle conv(c,e_k) with apex a has volume fraction τ_k. Moving its vertex c to o multiplies the volume by 3/4 while retaining the lateral face. The base cone has height one quarter of the pyramid height. On Q, s_i=(4/3)σ_i because s_i(a)=0 and s_i(o)=1. Its mean on lateral triangle k is therefore (8/9) mean_{e_k} σ_i by the vertex-average formula. The base slack takes values 0 on Q and 4 at a. These facts prove the displayed identities and give μ_ik≤(8−4√3)/3 for lateral i,k. The trapezoid above realizes equality in a pyramid. The apex projection and height are unrestricted.

For any convex three-dimensional polytope with centered polar normalization s_j(x)=1−a_j·x, take a physical facet F of area A_F and a neighboring facet G with ridge e=F∩G. Write π_F for orthogonal projection onto the linear plane parallel to F. The inward distance within F from its area centroid c_F to the ridge line equals s_G(c_F)/‖π_F a_G‖. Consequently for any source i with mean_F s_i>0,

    |e| (mean_F s_G) (mean_e s_i)
        ≤ 2(4−2√3) A_F ‖π_F a_G‖ (mean_F s_i).

This is the polygon inequality on F with f=s_i/mean_F s_i. If mean_F s_i=0, nonnegativity forces s_i to vanish throughout F, so both sides vanish. With f identically 1 one likewise obtains |e| mean_F s_G ≤ (2/3) A_F ‖π_F a_G‖.

## Normalized polar vectors within a physical facet

For a facet F with area centroid c_F and outer normal a_F, project orthogonally to its tangent plane with π_F. Write mᵢ=1−aᵢ·c_F and pᵢ=π_F(aᵢ)/mᵢ for i≠F. The polygon F−c_F has edge normals pⱼ at its neighboring facets j and unit right sides. For a source k≠F the normalized slack on F is f(x)=sₖ(x)/mₖ. Put τⱼ equal to the area fraction of the triangle from c_F to the edge shared with j and γⱼ=τⱼ f(midpoint of that edge). Then

    Σ γⱼ = 1,       Σ γⱼ pⱼ = −pₖ/2,       0 ≤ γⱼ ≤ 4−2√3.

A neighboring source edge has weight zero. The sum of the weights follows by integrating affine f on the edge triangles: on each triangle the mean is (1+2f(midpoint))/3, and the polygon mean is one. For the vector identity integrate the planar gradient of f on F. Its boundary flux is the sum of edge length times f(midpoint) times the unit conormal. Dividing by twice the polygon area gives the stated sum. Thus one obtains a capped source representation on each facet even for a source k that does not share an edge with F. Taking f=1 gives Στⱼpⱼ=0 and τⱼ≤1/3.

For the storage conventions of the [edge-moment verifier](../ten-edge-covariance/README.md), H_F=A_F/(V|a_F|) and W_Fj=length(F∩j)/(V|a_F×aⱼ|). Consequently τⱼ=W_Fj mⱼ/(2H_F) and the edge weights are rational for rational input. The [facet source replay](../ten-edge-covariance/facet_sources.py) checks every vector identity and every sharp scalar inequality on fifteen exact ten-face controls.
