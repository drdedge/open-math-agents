# Centroid obstruction for 42 fixed planar projections

For each of the 42 planar controls in ten-all-source/planar-data, let Q be the polygon given by aᵢ·q ≤ 1, where aᵢ are the listed planar coordinates. Every full-dimensional convex solid whose orthogonal projection is exactly Q has projected volume centroid c satisfying

    (−5,−1)·c > (1453/1000000) width(Q,(−5,−1)).

Thus none of these projections can occur with projected centroid zero, regardless of the convex floor and concave roof determining the fibers. Q specifies the full projection and therefore fixes the lateral supporting planes. A central section specified by the same inequalities leaves the full projection free. The conclusion applies to these 42 polygons rather than to every geometry with the corresponding blocker trees.

## One Jensen bound and one polygonal tent

Let g(q)=w·q for w=(−5,−1). For a full-dimensional convex solid projecting onto Q, the fiber length f(q) is nonnegative and concave, since interpolation between two fiber segments yields a segment in the intermediate fiber. Fubini gives the signed first moment ∫_Q gf and total mass ∫_Q f. The argument holds for every nonzero nonnegative concave thickness positive in the interior.

Write W = ∫_{g<0}|g| and let u = ∫_{g<0}|g|q / W. This point lies in the interior of Q. Jensen's inequality for the probability density |g|/W on the negative portion gives ∫_{g<0}|g| f ≤ Wf(u). Fan Q from u to each boundary edge. On each fan triangle let τ be the affine function taking value one at u and zero on that edge. Concavity gives f ≥ τ f(u) on the whole polygon. Set B = ∫_{g>0} gτ. Subtracting the estimates yields

    ∫_Q gf ≥ (B−W) f(u).

For all 42 polygons the exact checker obtains B > (7/5)W. For a quantitative projected-centroid bound let

    α = min_i (1−aᵢ·u) / max_{q∈Q}(1−aᵢ·q).

For every q∈Q, z=(u−αq)/(1−α) lies in Q by all its halfplane inequalities. Therefore f(u) ≥ αf(q). In particular ∫f ≤ area(Q) f(u)/α. Combining the estimates gives g(c) ≥ α(B−W)/area(Q). The replay divides this bound by the directional width to report a scale-independent ratio.

## Exact replay

Run `python -IB replay.py`. Pairwise boundary intersections satisfying every halfplane give Q's exact vertices. The checker sorts these around the origin by rational orientation, clips the polygon by g=0, and integrates linear and quadratic polynomials by a triangular fan. For an affine g with vertex values g₀,g₁,g₂ on a triangle T of area A, its integral against the barycentric coordinate λᵢ equals A(g₀+g₁+g₂+gᵢ)/12. This computes both the |g|-weighted centroid and the product gτ using rational arithmetic. The fixed integer direction is part of the proof; the replay performs no numerical search.
