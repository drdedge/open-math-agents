# The terminal split leaves both root–parent planes on tree 431

Let r=a₀ and v=a₈−a₉. For either terminal parent p=a₃ or p=a₇, the vectors r,p,v are linearly independent in every physical realization. In particular the two terminal siblings cannot differ by a vector in the plane of their parent and the root. The third coordinates of all ten normals in either basis (r,p,v) have magnitude less than 400. This complements the two [mid-arm bases](../ten-431-rank-chart/README.md) and leaves the 24 canonical root orders open.

## Coupling the gauge and the Euclidean length

Use the notation and inequalities of the [grouped-wall proof](../ten-431-grouped-facets/README.md). Put C=34657/100000, c=10/27, δ₀=1+1/C and G=1/12−2c(C−1/4). The endpoint projections qᵢ=−r·aᵢ satisfy q₈≥q₉=q after exchanging siblings. For an enclosure l≤q≤h, the root-source mass M on facets 8 and 9 is at least

    c + G/(h−1/4).

If q₄≤b<C, the remaining mass has negative root projection at most b, so M≥(1/3−b)/(C−b). This additional inequality is used when 4 ranks third. With m the best available lower bound on M, the square of the gauge of v in the symmetric hull of the ten normals exceeds

    R = (12/5) [(7+l/C)/6 − 16/(9δ₀m)]² / (3/5).

The bracket is positive on each retained interval. This is the grouped-wall covariance bound divided by the universal maximum facet variance.

The sibling normals lie in the ball centered at a₇/2 of radius |a₇|/2. Its point of smallest root projection is w=(a₇−|a₇|r)/2. The negative root projection there is at most C, by appending w as a weak fourth step to the path from the root to a₇. For a point in a Euclidean ball, squared distance from its supporting pole is at most the diameter times its linear depth from that pole, by expanding the ball inequality. As |a₇|≤1, both siblings have squared distance to w at most C−l. Hence |v|²≤4(C−l). The checker takes the smaller of this bound and the order-specific integer Gram bound from the grouped-wall replay.

## Plane and determinant bounds

At the third-depth normal p, the two-vector symmetric hull of r and p has inradius ρ=n sinα/√(1+n²+2n|cosα|), where n=|p| and α is its angle to r. The checker encloses α in eighth-degree intervals. The three-step root path bounds n from above and the two remaining angular steps to the negative root bound it from below, as in the [mid-arm replay](../ten-431-rank-chart/README.md). The strongest guaranteed endpoint on the arm is used. For an endpoint ranked first, second or third, its negative root projection is at least 1/3, (9−10C)/17, or (9−20C)/7, respectively, by the three weighted projection constraint.

On the full set of intervals the replay proves ρ>1/6 and Rρ²>(21/20)|v|². In the root–parent plane, the gauge of v would be at most |v|/ρ, contradicting this separation. For a quantitative bound, take k maximizing |det(r,p,aₖ)| and set t=det(r,p,v)/det(r,p,aₖ). Then v−taₖ is planar. Its gauge is at most (|v|+|t|)/ρ, so

    (1+1/ρ)|t| ≥ gauge(v) − |v|/ρ > (101/125)(1−√(20/21)) > 7/400.

This gives |t|>1/400. Every third coordinate in the stated basis is therefore bounded in magnitude by 400.

Run `python -IB replay.py` with standard Python 3. The computation verifies the prerequisite duals and bounds every displayed cell with rational arithmetic. [Verified output](REPLAY.txt)
