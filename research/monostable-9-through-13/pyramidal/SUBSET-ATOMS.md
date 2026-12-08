# Joint bounds on polygon edge weights

Let Q be a convex polygon of positive area A with area centroid c. For each edge k let τ_k be the area fraction of the triangle from c to k. For a nonnegative affine function f with f(c)=1 and any subset J of edges, put

    T = Σ_{k∈J} τ_k,         M = Σ_{k∈J} τ_k mean_k f,
    B(T) = 4T − 3T^(3/2).

Then

    max(0, 1−B(1−T)) ≤ M ≤ min(1, B(T)).

The edges in J may be disjoint in cyclic order. In a pyramid with lateral source i, this gives bounds on the total mass Σ_{k∈J} μ_ik by multiplying both sides by 2/3 and taking f=σ_i as in [the planar atom formula](PLANAR-ATOM.md).

## Area integral on a subset

Use uniform area probability on Q. The union D of the triangles from c to the selected edges has probability T because their interiors are disjoint. The mean of f on each triangle equals (1+2 mean_k f)/3 by affine interpolation. Thus

    ∫_D f = (T+2M)/3,        Σ_k τ_k mean_k f = 1.

It suffices to bound the integral of f on an arbitrary set of probability T.

## Tail integrals

Write L=max_Q f. Then L≤3. Indeed triangulate Q from a vertex attaining L. On each nondegenerate triangle the mean of f is at least L/3 since its other vertex values are nonnegative. Averaging gives the claim since E f=f(c)=1.

First suppose f is nonconstant. Its level sets have area zero. For t∈[0,L], set H(t)=Pr(f≥t). The square root of H is concave there. Indeed the superlevel sets are convex, and the superlevel at (1−λ)t+λu contains the Minkowski combination with weights 1−λ and λ of the superlevels at t and u. Apply planar Brunn–Minkowski to their areas. The result holds at L by continuity. Also H(0)=1, H(L)=0. Extend H by zero for t>L.

Compare H(t) with H₀(t)=(1−t/3)² on [0,3], extended by zero above 3. On [0,L], the concave function √H(t)−(1−t/3) starts at zero. Consequently its nonnegative set is an initial interval, possibly just the initial point. On [L,3] one has H≤H₀. Hence H−H₀ changes sign at most once from positive to negative. The total integrals of H and H₀ on [0,3] both equal 1, by the layer-cake formula for f and by direct integration for H₀. For each t∈[0,3], the integral of H−H₀ from t to 3 is therefore nonpositive. This follows before the crossing by subtracting the nonnegative initial integral from zero and after it by integrating the nonpositive difference. In particular

    E[(f−t)_+] ≤ ∫_t^3 (1−u/3)² du = (1−t/3)³.

For every measurable set of probability T, the pointwise inequality f 1_D ≤ t 1_D + (f−t)_+ now gives

    ∫_D f ≤ tT + (1−t/3)³ = 3T−2T^(3/2)   at t=3(1−√T).

This includes T=0 and T=1. For f constant the same integral estimate follows from T≤3T−2T^(3/2). Substituting the triangle integral yields M≤B(T). Applying that bound to the complementary edges proves the lower bound, and 0≤M≤1 follows from nonnegativity and the total mass identity.

## Exact check on an asymmetric trapezoid

Take the cyclic vertices (0,0), (2,0), (1,1), (0,1). The area is 3/2 and the area centroid is (7/9,4/9), obtained by area-weighting the centroids of the two triangles along the diagonal from (0,0) to (1,1). Choose f=9x/7, the normalized left-edge slack. The weights and means are

| Edge | τ_k | mean_k f | τ_k mean_k f |
|---|---:|---:|---:|
| Bottom | 8/27 | 9/7 | 8/21 |
| Slanted right | 7/27 | 27/14 | 1/2 |
| Top | 5/27 | 9/14 | 5/42 |
| Left | 7/27 | 0 | 0 |

For the slanted and top edges together, T=4/9 and M=13/21. The joint upper bound is B(4/9)=8/9, with exact margin 17/63. The complementary mass 8/21 is at most B(5/9)=(20−5√5)/9. Indeed √5<9/4 gives B(5/9)>35/36>8/21. Thus both subset inequalities hold. By comparison, adding the two universal single-edge caps gives 8−4√3>1 since 49>48.

The total variation between the two edge distributions is therefore at most **4/9**: maximize B(T)−T=3T(1−√T) over [0,1]. This constant is sharp even for pentagons. At heights 0, 1/3 and 1 take centered horizontal intervals of half-widths 1, 2/3+ε and 0, and interpolate linearly between successive heights. For small positive ε these sections give five genuine edges. The centroid height g tends to 1/3. For the source f=z/g the two upper edges have average height 2/3. The triangles from the centroid to those two edges tend in union to the triangle above height 1/3 of the limiting uncreased triangle. Their combined area fraction T therefore tends to (2/3)²=4/9, and their excess mass T(2/(3g)−1) tends to 4/9. The [volume analogue](../ten-edge-covariance/SUBSET-MASSES.md) gives the sharp constant 27/64 in three dimensions.
