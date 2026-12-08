# Every pyramid over a centrally symmetric polygon with at most eighteen sides has two stable facets

Let the base have 2m sides. The elementary angular bound below covers m≤8. The final disk bound covers m≤9. The base may have any eccentricity. The apex can lie anywhere outside its plane. The conclusion holds after every invertible affine transformation, which preserves the defining class. A facet here is stable only if its foot from the uniform-volume centroid lies in its relative interior. Feet on facet boundaries are allowed in the hypotheses.

Use the lateral polar coordinates derived in [the eccentricity argument](ECCENTRIC.md). The base normal is a₀=−3(s,h), the lateral normals are (s+u_i,h), and h>0. The polygon K with cyclically ordered vertices u_i is a linear image of the polar of the base about its area centroid. For a centrally symmetric base this gives u_(i+m)=−u_i, with indices modulo 2m. Write S=|s|. The planar shift s can have any direction or magnitude.

**A strictly stable base.** Choose a lateral polar normal a of maximal lateral norm. Distinct lateral normals b satisfy a·b<|a|², by Cauchy–Schwarz. If a·a₀≥|a|² then |a₀|>|a|. This gives |(a+a₀)/2|>|a|, although −(a+a₀)/2 lies in the lateral hull by the factor-two inclusion from the eccentricity argument. Thus a is strictly stable as well.

**A base with a boundary or exterior foot.** For some lateral vertex u_i the base foot satisfies a₀·(s+u_i,h)≥|a₀|², equivalently

    −s·u_i ≥ 4(S²+h²).

In particular S>0. Central symmetry supplies the opposite vertex −u_i. Its translated version has projection along s/S strictly greater than 5S. Therefore, for any lateral vertex w=s+u of maximal planar norm R=|w|, we have R>5S. Its opposite cyclic vertex is w'=s−u=2s−w. In the direction d=w/R this gives

    −w'·d ≥ R−2S > 3R/5,   and   |w'| > 3S.

Every lateral vertex z of norm greater than 3S has strict slack against the base, since

    |(z,h)|² − (z,h)·a₀ = |z|² + 3z·s + 4h² > 0.

In particular the maximal vertex w is strictly stable. Assume it is the only strictly stable face and start at w'.

**Why neighbors suffice, including boundary contacts.** On a lateral triangular facet the three adjacent facet planes cut out precisely its three edge halfplanes in its own supporting plane. The triangle is their intersection. If its foot fails to lie strictly in the triangle, at least one of those three edge inequalities is an equality or is violated. The corresponding facet is a weak blocker. For distinct polar vertices a,b, weak blocking means a·b≥|a|² and implies |b|>|a|. For two lateral vertices their common height h cancels, and their planar norms increase strictly.

Starting at w', the base inequality stays strict because every subsequent planar norm is at least |w'|>3S. Thus a path can always take an adjacent lateral weak blocker, along the cycle of 2m sides, until reaching a strictly stable facet. Increasing norms exclude revisits, reversals, and cycles. On a simple cycle a path from w' to the unique stable vertex w must follow one of the two arcs, both exactly m edges long. Nonadjacent lateral inequalities may also be violated, but this construction specifically chooses an edge neighbor at each step.

**The angular bound.** Write z₀=w', z_m=w. Let θ_j be the angle between z_(j−1) and z_j. Weak blocking gives |z_(j−1)|≤|z_j|cos θ_j with 0≤θ_j<π/2. Let β be the angle between −d and w'; then 0≤β<π/2. The circular triangle inequality yields β+Σθ_j≥π, since the directions begin at −d and end at d. Multiplication gives

    (−w'·d)/R ≤ cos β ∏ cos θ_j.

Pad the m+1 angles with zeros to obtain nine angles. The function log cos is concave and decreasing on [0,π/2). Jensen's inequality bounds the product by cos(π/9)⁹. This is strictly less than 3/5. Indeed, x=cos(π/9)>1/2 satisfies 4x³−3x=1/2, the cubic is strictly increasing above 1/2, and 4(47/50)³−3(47/50)>1/2. Finally 5·47⁹<3·50⁹. The strict upper bound contradicts the lower bound −w'·d>3R/5. Hence a second strictly stable facet exists.

This proves the claim for up to 16 base sides, equivalently up to 17 facets of the solid. In the 10–13-facet range it applies to all centrally symmetric decagonal and dodecagonal bases, yielding 11- and 13-facet pyramids respectively.

## A disk bound extends the result to eighteen base sides

For m≤9, scale the maximal radius to one and put q=w'/R. Its distance to −d is 2S/R<2/5. Put ρ=|q|, let θ be its angle from d, and write y=cos θ. The disk lies in the negative d half-plane, so y<0. The distance from −d to the line through q and 0 is |sin θ|<2/5. Thus −y>√(21/25)>9/10 and θ>π/2.

Pad the at most nine lateral edge angles with zeros. Their sum is at least θ, so log-cosine concavity gives ρ≤x⁹ for x=cos(θ/9). In fact x⁹<9/10. Indeed, log cos t≤−t²/2 follows by integration from tan t≥t. Using θ>π/2 and π>3 gives x⁹<exp(−1/8)<8/9<9/10. The squared distance 1+ρ²+2ρy therefore decreases on the whole interval 0≤ρ≤x⁹, because x⁹<−y.

The Chebyshev identity y=T₉(x) now implies

    25|q+d|²−4 ≥ 25(1+x¹⁸+2x⁹T₉(x))−4
                 = 21+450x¹⁰−6000x¹²+21600x¹⁴−28800x¹⁶+12825x¹⁸.

The last polynomial is strictly positive on [0,1]. Run `python -B central_nine.py` for the exact certificate. It converts the power coefficients to degree-eighteen Bernstein coefficients and bisects from [0,1] using de Casteljau averages. All six terminal intervals have strictly positive coefficient lists, at maximum depth five. This contradicts |q+d|<2/5 and proves that no homogeneous pyramid on a centrally symmetric polygon of up to eighteen sides can be monostable, including after arbitrary affine maps.
