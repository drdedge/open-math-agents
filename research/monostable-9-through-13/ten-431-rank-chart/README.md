# A bounded coordinate system for every physical tree-431 candidate

Let r=a₀, normalized to |r|=1, and v=a₈−a₉. For **either** mid-arm normal p=a₂ or p=a₆, the three vectors r,p,v are linearly independent. If aᵢ=Aᵢr+Bᵢp+Cᵢv, then |Aᵢ|+|Bᵢ|<19 and |Cᵢ|<24 for all ten normals. Equivalently, the sibling height difference satisfies

    |det(r,p,v)| > (1/24) maxᵢ |det(r,p,aᵢ)|.

This eliminates the planar dependency branch for both middle normals on all 24 canonical orders, even for arbitrarily anisotropic bodies. The determinant bound is relative to the geometry's own thickness. It supplies one coordinate system throughout the open problem for this tree and leaves the 24 projection orders open.

## In-plane bound

Let C=34657/100000. All three depth-four leaves have negative root projections qᵢ=−r·aᵢ≥(9−20C)/7, since the weighted sum of their three negative projections with coefficients 10,10,7 is at least 9 and each projection is below C. The weakest bound occurs when the selected endpoint has coefficient 7. Each middle normal p has a depth-four descendant. At angle α to r its length n satisfies

    (9−20C) / [7 cos((π−α)/3)³] ≤ n ≤ cos(α/2)².

The upper bound uses the two-step root path. The lower bound follows by applying the three-step cosine product to the remaining two edges and the final negative scalar projection. [Path derivation](../ten-431-projection/README.md)

In E=span(r,p), the inradius of the symmetric quadrilateral conv{±r,±p} is n sinα / √(1+n²+2n|cosα|). This is the smaller distance from zero to the lines containing its two types of edges. The ratio n/√(1+n²+2n|cosα|) increases in n. The replay partitions α in quarter-degree intervals, bounds the trigonometric quantities outward, tests the lower norm against the upper norm and verifies an inradius strictly larger than 1/3 throughout every retained interval.

## Transverse bound

Let L=conv{±aᵢ : 0≤i≤9}, and let its gauge at w be inf{t≥0 : w∈tL}. The [grouped-facet bound](../ten-431-grouped-facets/README.md) gives vᵀΣv>0.3925 and |v|²<0.045, where Σ is uniform volume covariance. Every aᵢ satisfies aᵢᵀΣaᵢ≤3/5. By the triangle inequality in the covariance norm, the gauge of v exceeds 101/125. On E, the gauge is at most three times the Euclidean norm by the inradius bound.

Take k maximizing |det(r,p,aₖ)|, which is positive since the normals span three dimensions. Write t=det(r,p,v)/det(r,p,aₖ), so v−taₖ lies in E. Since |aₖ|≤1 and |v|<17/80, the triangle inequality for the gauge gives

    101/125 < gauge(v) ≤ |t| + 3 |v−taₖ| ≤ 4|t|+3|v|.

The resulting |t|>1/24 proves the determinant inequality. The coefficient Cᵢ of v is the corresponding determinant ratio, so |Cᵢ|<24. Finally aᵢ−Cᵢv has Euclidean norm at most 1+24(17/80). Its gauge in the two-vector quadrilateral is |Aᵢ|+|Bᵢ| and is at most three times this norm.

Run `python -IB replay.py` with standard Python 3. It replays the grouped wall argument and its integer Gram duals, then verifies the angular intervals and the rational bounds above. [Verified output](REPLAY.txt)
