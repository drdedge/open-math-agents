# Every pyramid or homothetic frustum over an affine-regular nonagon has two strictly stable facets

The base may be any nonsingular planar affine image of a regular nonagon. The apex of the pyramid and the translation of the smaller cap of a frustum are unrestricted. Thus the result covers every affine image of these 10-face pyramids and 11-face frusta with uniform density. Feet on the boundaries of facets do not count toward the two strictly stable facets.

## Polar coordinates and opposite edges

Use polar normals normalized to give the inequalities a·x≤1 about the volume centroid. In the virtual-apex coordinates of the [frustum derivation](../homothetic-frusta/README.md), the lateral normals are aᵢ=(wᵢ,h)=c+(uᵢ,0), where c=(s,h), h>0 and S=|s|. The large cap has normal −bc, with b≥3. For a pyramid b=3 and there is only one cap. A proper frustum with cap ratio 0<k<1 also has a small cap with normal tc, where 0<t<b. The cap-height formulas are A=1/(1−k), g=(1+2k+3k²)/(4(1+k+k²)), b=(A−g)/g and t=(A−g)/(1−g). Equal caps are covered by the [prism theorem](../oblique-prisms/THEOREM.md).

The uᵢ are an invertible planar linear image of the vertices of a centered regular nonagon. Write γ=cos(π/9). The midpoint of the edge joining uᵢ₊₄ and uᵢ₊₅ is −γuᵢ, with indices taken modulo 9. Hence (1+γ)c−γaᵢ is the midpoint of the corresponding two lateral normals. For any nonconstant linear functional, one may choose its minimizing and maximizing vertices four or five cyclic steps apart. Indeed its values have the form C+D cos(2πi/9−φ), with D>0, and the nearest sample angles to φ and φ+π have that index separation, including ties.

A weak blocker of a has normal a′ with a·a′≥|a|², which implies |a′|>|a| for distinct normals. A facet whose foot is outside its relative interior has a weak blocker among its edge neighbors, since their halfplanes cut out the facet in its plane. For lateral neighbors the blocking test reduces to w·w′≥|w|². Thus their planar radii increase strictly along a blocking path. Each edge with angular change θ gives |w|≤|w′|cos θ. The same inequality holds for full polar normals on any blocking edge.

We repeatedly use the following angular estimate. For M acute or zero angles of sum at least π, the product of their cosines is at most cos(π/M)^M, by concavity of log cosine. One can pad a shorter list with zeros. Since log cos x≤−x²/2, this upper bound is at most exp(−π²/(2M)).

## When a cap is strictly stable

If the large cap fails strict stability, a lateral blocker has larger norm than either cap, so a maximal-norm lateral facet is strictly stable. Thus a stable small cap always has a second stable face. If both caps are stable the conclusion is immediate.

Suppose the large cap is stable and, when present, the small cap is unstable. Choose a maximal-norm lateral normal a. In a frustum the small cap has a lateral blocker of larger norm and therefore cannot block a. If −bc blocks a, then −a·c≥|a|²/b and |c|>|a|/b. Consequently

    |(1+γ)c−γa|² > [γ+(1+γ)/b]² |a|².

This contradicts lateral maximality whenever γ+(1+γ)/b≥1, since the point on the left belongs to the lateral hull. This covers the pyramid and all k≤1/2, for which A≤2, g≥1/4 and b≤7. Here γ>93/100 by cos x≥1−x²/2 and π<22/7.

For k≥1/2, suppose the large cap were the only strictly stable face. Following weak blockers would give a path from the small cap to the large cap of at most ten edges, since norms strictly increase and there are eleven facets. The endpoints are antiparallel. The angular estimate in the full polar space gives t/b≤cos(π/10)^10. But t/b=g/(1−g)≥11/17, since g is increasing and g(1/2)=11/28. In contrast, exp(−π²/20)<11/17, by π>3 and exp(9/20)>1+9/20+(9/20)²/2>17/11. This proves the stable-cap cases.

## When every cap fails strict stability

Let R=maxᵢ|wᵢ| and choose a maximizing w. A large-cap blocker has norm greater than either cap, so (w,h) is strictly stable. Suppose it is the only strictly stable facet. A blocker of the large cap satisfies

    −s·w₋ ≥ bS²+(b+1)h².

Thus S>0. We may take w₋ to minimize s·wᵢ, and choose w₊ maximizing s·wᵢ at a cyclic distance of four or five from w₋. The opposite-edge midpoint at w₋ gives

    −w₋·(s/S) ≥ bS+(b+1)h²/S ≥ b|c|,
     w₊·(s/S) ≥ (γb+1+γ)S+γ(b+1)h²/S ≥ (γb+1+γ)|c|.

The last inequalities use |c|≤S+h²/(2S) and γ(b+1)≥1.

**Paths from the two extrema.** From w₋ every subsequent lateral vertex on an increasing blocking path exceeds both caps in full norm. From w₊, in a proper frustum, the small cap cannot be encountered because w₊ maximizes the same axial functional that weakly blocks the unstable small cap, and so its full normal already exceeds the small cap in norm. A path from a₊=(w₊,h) to −bc is also impossible. The opposite-edge identity implies a₊·c≥(γb+1+γ)|c|². A path through distinct lateral vertices and ending at the large cap has at most nine edges. Include the initial acute angle from c to a₊; together with the edge angles their sum is at least π. Multiplication and the angular estimate give

    γ < (a₊·c)/(b|c|²) ≤ cos(π/10)^10 < 11/17,

a contradiction. This argument also protects w₊ in the pyramid. Hence, from either extremum we can always follow lateral edge neighbors until reaching the purported unique strictly stable face.

**Large maximal radius.** Suppose R>[b|c|+(1+γ)S]/γ. At least one of the two vertices opposite the maximizing w has planar projection along −w/R at least γR−(1+γ)S>b|c|. It and every later vertex on an increasing path exceed both caps in full norm. Its neighbor path must reach w along one of the two arcs of four or five edges. The initial angle with −w/R and these edges have total angle at least π. Thus

    bγ/(b+1+γ) < [γR−(1+γ)S]/R ≤ cos(π/6)^6 = 27/64.

The left inequality uses |c|≥S. Its left side is at least 3γ/(4+γ)>27/64, a contradiction.

**Remaining radii.** Here R≤(b+1+γ)|c|/γ. Choose lateral paths from each extremum to w, following a fixed choice of outgoing neighbor wherever two choices exist. Truncate each path at their first common vertex. The two prefixes form a simple arc between the extrema and hence have at most five edges altogether; one prefix may be empty. Include the two initial angles between their respective start vectors and −s and +s. Following the first prefix and reversing the second then connects opposite directions, so these at most seven angles have sum at least π. Their edge inequalities telescope to

    [−w₋·(s/S)] [w₊·(s/S)] / R² ≤ cos(π/7)^7 < 1/2.

Indeed π>3.14 yields π²/14>7/10 and the cubic Taylor lower bound gives exp(7/10)>2. But the lower bounds for the projections give

    [−w₋·(s/S)] [w₊·(s/S)] / R²
       ≥ b(γb+1+γ)γ²/(b+1+γ)²
       ≥ 3(1+4γ)γ²/(4+γ)² > 1/2.

For c₀=1+γ, the derivative of b(γb+c₀)/(b+c₀)² is c₀[(2γ−1)b+c₀]/(b+c₀)³>0. The last expression increases in γ, and substitution of 93/100 already gives more than 1/2. This last contradiction proves the claim.

For the corresponding eleven-sided cap result see the [odd-cap analysis](../homothetic-frusta/ODD.md).
