# Thin lateral polar polygons give two stable lateral facets

Consider a homogeneous frustum with arbitrary convex, unequal homothetic polygonal caps, any shear, and any number of sides. In the [virtual apex coordinates](README.md), put c=(s,h), S=|s|, h>0. The larger and smaller cap normals are −bc and tc. The lateral normals are (wᵢ,h), where wᵢ=s+uᵢ. Write K=conv(uᵢ) in the Euclidean plane perpendicular to the virtual apex vector. Let R=max|uᵢ| and choose a unit e with Re in K. Suppose

    maxᵢ |uᵢ·e_perp| ≤ R/120.

If both caps fail strict stability, at least two different lateral facets are strictly stable. Thus a lateral facet cannot be the only stable one. Together with the [cap-root obstruction](CAP-ROOT.md), this excludes monostability entirely when there are at most fifteen cap sides. There is no central-symmetry hypothesis. The strip condition concerns the physical image under examination, and can change under an affine transformation.

Assume both caps are nonstrict. A larger-cap blocker has planar position X=s+u and a smaller-cap blocker has planar position Y. With the [centroid inclusion](CAP-ROOT.md), −K/2⊂K. For the cap scale ratio 0<k<1 one has b≥3 and b−2≤t<b−1. The first bound on t follows from the formula for 2−b+t in [the eleven-gon proof](ODD.md). For the second bound, b−t−1 has numerator 3k⁴+4k³−2k²+4k+3 and denominator (k²+2k+3)(3k²+2k+1), both positive. Cap blocking gives

    −s·u ≥ (b+1)|c|²,      s·Y ≥ tS²+(t−1)h².

Hence S>0. The full normals of X and Y respectively exceed b|c| and t|c| in norm. Write x=|c|/S≥1.

For a unit axis f, let W=maxᵢ |wᵢ·f_perp|. In each open half w·f>0 or w·f<0, choose a vertex of greatest planar norm. If its norm exceeds W, it has strict slack against every lateral vertex. In its own half this follows by Cauchy–Schwarz and distinctness. Across the dividing line, including vertices on it, the planar dot product is at most W². The common height cancels. It remains to ensure strict slack against the caps.

**Long radius.** If R≥3b|c|, use f=e. From Re and −Re/2 in K, the translated polygon reaches both sides to absolute axial coordinate at least R/2−S. This exceeds b|c| since S≤R/9 and b|c|≤R/3. It also exceeds W≤R/120+S. Both half maxima strictly dominate both caps in full norm and are strictly stable.

**Shorter radius.** Suppose R<3b|c| and put r=|u|, f=u/r for the larger-cap blocker. We have r≥(b+1)Sx² and r≤R<3bSx, so x<3. The sine of the angle between e and f has magnitude at most R/(120r). For any v∈K one obtains |v·f_perp|≤(R/120)(1+R/r). As R/r<3/x,

    W < S + (3bS/120)(x+3) ≤ (1+3b/20)S.

The positive half contains X: its f projection is at least r−S≥bS>W. Its half maximum has full norm at least that of X and therefore exceeds both cap norms.

For every vertex z in the negative half, s·f<0 and z·f<0 give s·z≥−SW. Consequently |z|²>bSW is sufficient for strict slack against the large cap: the slack is |z|²+b s·z+(b+1)h².

For 3≤b≤5, the point −u/2∈K ensures that some negative-half vertex has absolute f coordinate at least

    r/2−s·f ≥ r/2+(b+1)S²x²/r ≥ S[(b+1)x²/2+1] ≥ (b+3)|c|/2.

The middle expression increases for r≥(b+1)Sx². The final inequality follows by factoring (x−1)((b+1)x−2)≥0. This lower bound exceeds t|c| since t<b−1≤(b+3)/2. It also exceeds W≤7S/4, and its square is at least 9S²>bSW, using b≤5. Thus the negative-half maximum is strictly stable.

For b≥5, one has W≤(7b/20)S and t≥b−2≥3b/5. A vertex y on the nonnegative f side has s·y≤SW because s·f<0. The smaller-cap blocker Y has s·Y≥tS²>SW, so Y is in the negative half. Its planar norm is at least tS, which exceeds W and whose square exceeds bSW since 9/25>7/20. The negative-half maximum therefore also satisfies the large-cap slack bound. Its full norm is at least that of Y, strictly greater than the small-cap norm. This supplies the second strictly stable lateral facet.
