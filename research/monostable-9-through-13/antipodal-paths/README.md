# Antipodal blocker paths and parallel facets

Let two distinct facets of a nondegenerate homogeneous monostable polyhedron have opposite unit outward directions u and −u. Measure plane distances h₊, h₋ and hᵣ from the volume centroid, with r the unique stable facet. For a horizontal unit vector E perpendicular to u, count the other polar face normals with strictly positive dot product with E. Write D for the maximum of this count over the unit circle. Then

    hᵣ² / (h₊ h₋) < cos(π/(D+1))^(D+1) ≤ cos(π/(n−2))^(n−2),

where n is the total number of faces. The existence of such a body in particular requires D+1>2. The result also applies to any prescribed interior reference point for which exactly one face is stable and all other feet are strictly outside.

## Angular proof

Write aᵢ for the outward covectors of the halfspaces aᵢ·x≤1 after translating the reference point to the origin. The length of aᵢ is 1/hᵢ. Pick one strict blocking face for each unstable foot. On a directed edge from i to its blocker j, aᵢ·aⱼ>|aᵢ|². Thus |aᵢ|/|aⱼ| is strictly less than the cosine of their angular separation. Norms strictly increase, so all blocker chains end at the unique stable root. The chosen edges form a rooted tree.

Join the two antipodal labels in this tree, and let b be the common ancestor where their rootward chains first meet. Multiplying the edge inequalities shows that |a₊| |a₋| / |a_b|² is strictly smaller than the product of the edge cosines. Since |a_b|≤|aᵣ|, the same strict upper bound holds for hᵣ²/(h₊h₋).

Draw the tree path on the unit sphere, taking the shorter great-circle arc between successive directions. Going from u to −u, the continuous path meets the equator perpendicular to u. Choose any crossing point E. Along the path, take the last vertex at or before E with nonpositive dot product with E and the first such vertex at or after E. These exist because both endpoints lie on the equator perpendicular to E. The stretch between these selected vertices goes through E, has angular length at least π, and contains only vertices with strictly positive dot product with E in its interior. It has at most D+1 edges. This also covers a crossing E at a vertex, since E·E=1.

All tree edge lengths in angular units belong to [0,π/2). Dropping factors outside the selected stretch can only increase the product of cosines. On the stretch, append zero angles to obtain D+1 terms. Concavity of log cosine and monotonicity of cosine bound the product by cos(π/(D+1))^(D+1). Boundedness of the body puts the origin in the interior of the convex hull of its polar normals. For every horizontal E, some lateral normal therefore has strictly negative dot product with E. The two antipodal normals have zero dot product. Hence D≤n−3. Padding with additional zero angles proves the second bound.

## Consequence for a prismatoid

When one of the two polygonal caps is the unique stable facet, put B for its area, A for the opposite cap area and r=√(B/A). The mixed-area centroid formula in the [cap-area calculation](../prismatoid-caps/README.md) implies B>A and

    (3+2r+r²)/(1+2r+3r²) ≤ h_stable/h_opposite < c,

where c=cos(π/(D+1))^(D+1). The positive root of (3c−1)r²−2(1−c)r−(3−c)=0 therefore gives a strict lower bound for r whenever c>1/3. For c≤1/3 a unique stable cap is impossible because the displayed left side is greater than 1/3 at finite r. For thirteen facets one may use D+1=11. The cap area ratio must exceed **4.2938697676**. If the eleven lateral horizontal directions are equally spaced on the oriented circle, D=6, and the required ratio exceeds **14.5016571356**. All distances and blocker angles use the original Euclidean metric.

The horizontal projections of the adjacent normals to either polygonal facet positively span its plane. Indeed they are positive multiples of the outward edge normals of a bounded polygon. Thus each of the two facets has a neighbor with negative dot product with E. If the facets have disjoint neighbor sets, these are distinct labels and D≤n−4. In a prismatoid each lateral facet corresponds to one direction in the union of the cap polygons' oriented edge normals. If the two polygons share no such direction, the above disjointness holds and the thirteen-facet cap-area ratio must exceed **5.1212540995**.

There is a sharper bound when both cap polygons are equiangular. Their p and q edge normals form regular sets of points on the circle. For disjoint sets, p+q=11, and an open semicircle contains at most ⌈p/2⌉+⌈q/2⌉=6 of them. The area ratio must then exceed **14.5016571356**. If the sets intersect, align a common direction with angle zero. Their intersection consists of gcd(p,q) equally spaced directions. For 3≤p≤q≤11 the equation p+q−gcd(p,q)=11 has just two solutions, (5,7) and (11,11). In the former D=7 and the area ratio must exceed **8.8923953236**. In the latter D=6. The replay enumerates these pairs and the exact maximum occupancy of their oriented semicircles. Thus every such prismatoid with equiangular caps and a unique stable cap must exceed the smaller area threshold, including arbitrary rotations and cap edge lengths.

## Consequence for the thirteen-face half-turn path

On the remaining [six-orbit path](../halfturn/thirteen/six-chain/README.md), follow the signed unit directions of the blockers from the unit upward root to the sixth orbit, and append the downward unit direction. Multiplication of the six blocker inequalities and the final direction cosine bounds the magnitude d of the lowest axial component by the product of these seven cosines. This is the same angular argument, with the added downward direction used only for its final projection factor.

At any equatorial crossing E on this seven-link path, the stretch bracketed by the two nonpositive vertex projections has angular length at least π. If it had at most five edges, the full product would be at most cos(π/5)^5<0.349, contrary to the certified lower bound on d. Consequently at most one edge can be omitted. The chosen directions of orbits 2 through 5 all have strictly positive projection on E, and at least one of orbits 1 and 6 also does. If d≥27/64, a stretch of six edges also fails since cos(π/6)^6=27/64 and the blocker inequalities are strict. In this subband all six chosen directions have strictly positive projection on E.

Run `python -IBS replay.py` for rational enclosures of the numerical comparisons.
