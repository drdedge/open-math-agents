# Neither cap can be the uniquely stable facet for at most fifteen cap sides

Let a homogeneous frustum have arbitrary convex homothetic caps with n sides and any oblique shear. For n≤15, either both caps are strictly stable or at least one lateral facet is strictly stable. In particular a monostable frustum in this class must rest on a lateral facet. No symmetry, distortion bound or assumption on boundary feet is required. For equal cap sizes the [oblique prism argument](../oblique-prisms/THEOREM.md) applies.

Use the [virtual apex normalization](README.md) with cap normals −bc and tc, 0<t<b, for size ratio 0<k<1, and distinct lateral normals aᵢ=c+uᵢ in an affine plane through c. They are normalized at the uniform volume centroid. Write K=conv(uᵢ). The centered cap is centered at its *area centroid* here. Its polar, and hence the linear image K, satisfy −K/2⊂K. Indeed for a centroid-centered planar polygon and a projection range [−l,L], triangulate from a vertex at −l. Every triangle centroid has projection at most (−l+2L)/3, so l≤2L. Applying this in all directions proves the inclusion, which passes to the polar and invertible linear images. The virtual apex projection identifies K with such an image even for an asymmetric cap: at the larger cap's area centroid x₀, proportional to the virtual apex vector, uᵢ·x₀=0; on the cap plane the inequalities reduce to uᵢ·(x−x₀)≤1−c·x₀.

**Necessary conditions for any side count.** Put

    t/b = (1+2k+3k²)/(3+2k+k²),
    3/b = (1+k+k²−3k³)/(1+k+k²+k³).

If the larger cap is the unique stable facet there exists z∈(0,1) satisfying

    max{t/b, (3/b+z²)/2} ≤ z cos(arccos(−z)/n)ⁿ.                (1)

A nonstrict facet has an edge-neighbor weak blocker, whose full normal has strictly larger norm. If the larger cap is nonstrict, its blocker exceeds both cap norms. A lateral of greatest full norm is then strictly stable. This already excludes the smaller cap as a sole stable facet.

For (1), suppose the larger cap is the sole stable facet. The small cap must be nonstrict, so a lateral weakly blocks it. Set p=maxᵢ aᵢ·c/|c|² and choose a lateral Y attaining p. Then p≥t, Y weakly blocks the small cap, and |Y|>t|c|. Take any lateral a of greatest norm. Neither another lateral nor the small cap can block it. By hypothesis it fails strict stability and is weakly blocked by −bc, whence −a·c≥|a|²/b. By the inclusion, the point (3c−a)/2 lies in the lateral hull. Consequently

    p ≥ (3+|a|²/(b|c|²))/2.

Start at Y and follow edge-neighbor weak blockers to −bc. Strict growth excludes repeats and the small cap. Let H be the last lateral on the path, allowing H=Y. Define z=|H|/(b|c|), so 0<z<1. Since −bc weakly blocks H, the angle between H and −c is at most arccos z. The initial angle from c to Y and the angles on the path from Y to H sum to at least arccos(−z), by the angular triangle inequality. There are at most n of these angles, all less than π/2. Each blocking angle has cosine at least the ratio of the earlier to the later norm. Incorporating the initial cosine p|c|/|Y| gives

    p|c|/|H| ≤ cos(arccos(−z)/n)ⁿ.

This follows by padding with zero angles and using concavity and monotonicity of log cos. Since |a|≥|H| and p≥t, both terms on the left of (1) follow with the *same* z.

**A direct contradiction for n≤11, covering up to thirteen facets.** The path from the small cap to the large cap consists of at most twelve steps and sweeps at least π. Thus t/b≤cos(π/12)¹². The ratio t/b increases with k. At k=21/40 it exceeds cos(π/12)¹²=((2+√3)/4)⁶, so we need only k≤21/40, where b≤b(21/40)<30/7. Monotonicity follows from b=3+12/(k⁻³+k⁻²+k⁻¹−3).

For z≤9/20, inequality (1) gives 3/b≤2z−z²≤279/400<7/10. For z≥9/20 one has arccos(−z)>2, since cos 2≥1−2+2/3−4/45>−9/20. By log cos x≤−x²/2, and completing the square,

    3/b ≤ 2z exp(−2/11)−z² ≤ exp(−4/11) < 7/10.

The last inequality follows from the first three exponential series terms. This contradicts b<30/7.

**A rational certificate for n≤15.** For a fixed angular distance, allowing more angles only increases the Jensen bound (pad with zeros). It is sufficient to exclude (1) at n=15. Put θ=arccos(−z)∈[π/2,π]. All points lie in [3/2,22/7]×[0,1] in (θ,k). On each rectangle use the increasing function t/b at the left k endpoint, the decreasing function 3/b at the right k endpoint and a lower bound on −cos θ for the lower bound in (1). For the upper bound multiply an upper bound on −cos θ by cos(θ_low/15)¹⁵, using positive rational Taylor upper bounds for the latter. On the physical interval, −cos θ increases in θ, and near π its global upper bound is 1. Degree-sixteen and degree-eighteen cosine Taylor polynomials give upper and lower enclosures by alternating remainders.

Run `python -IBS cap_root_replay.py`. The standard-library verifier bisects only where its rectangle bounds overlap. All 120 terminal rectangles strictly violate (1), at maximum depth 14. The k=1 endpoint in this computation uses the continuous limiting ratios; the equal-cap geometry is covered separately.
