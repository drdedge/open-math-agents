# Sections bounded by three nearly equiangular pairs of strips

Consider the 13-face half-turn six-link path, with the six paired facets labelled along the path. The existing direction-partition test excludes 46 of the 90 assignments to three classes at arbitrary angles. The area test here excludes **43 additional assignments** when the three unoriented horizontal directions are equiangular. These exclusions also hold if the minimum of the three absolute pairwise sines is at least 0.9999999 times their maximum. The full axial band is 349/1000 ≤ d ≤ 481/1000, with the stable plane at height 1. [Axial reduction](../six-chain/README.md) · [Earlier exclusions](../direction-partitions/README.md)

## Exact area of three strips

Let u₁,u₂,u₃ be the three unit horizontal normals and set δᵢ equal to the absolute determinant of the other two. Their distinct unoriented directions give δᵢ>0. The signed two-dimensional determinant identity gives a choice of signs for which δ₁u₁+δ₂u₂=δ₃u₃. At any fixed height the strip halfwidth in group i is the minimum Wᵢ of its member halfwidths. In coordinates X=δ₁u₁·x and Y=δ₂u₂·x the constraints are |X|≤δ₁W₁, |Y|≤δ₂W₂ and |X+Y|≤δ₃W₃. The area conversion factor is constant over all sections.

Write F(a,b,c) for the area in these coordinates, with arguments sorted so a≤b≤c. Permutations preserve area because permuting X,Y and −X−Y acts by a linear map of absolute determinant one. The rectangle of area 4ab loses two corner triangles, each of area max(0,a+b−c)²/2. Therefore

    F(a,b,c) = 4ab − max(0,a+b−c)².

This function is increasing in each width in the weak sense and homogeneous of degree two. For equal δᵢ the section areas are proportional to F(W₁,W₂,W₃). The checker evaluates this expression on outward bounds for the three group widths. For a positive-height upper bound, two finite widths suffice because their parallelogram contains the section. The independent two-smallest-ratio bound remains valid and may improve the area comparison on individual pairs of height slabs. All integration and certified endpoint comparisons follow the [two-direction checker](../two-directions/README.md).

For unequal δᵢ put r=min δᵢ/max δᵢ. Monotonicity and homogeneity bound F(δ₁W₁,δ₂W₂,δ₃W₃) between (min δᵢ)² F(W₁,W₂,W₃) and (max δᵢ)² F(W₁,W₂,W₃). On the same axial data, the moment ratio for the true sections is therefore at least r² times that of the fictitious equal-angle sections. The latter satisfy both bounds used in the checker. The common lower bound on r stated above keeps the certified moment ratio strictly greater than one, contradicting the volume centroid condition.

## Replay

Run `python -IB replay.py` with Python 3 and a C++17 compiler. An optional worker count runs distinct assignments in parallel. The driver regenerates the rational cosine enclosures and every recorded leaf. It checks distinctness against the earlier 46 assignments, which have their own replay in the linked directory. Each mask's least significant bit denotes orbit 1. The lists here certify parallelism assignments on the specified path. They do not exclude a general 13-face polyhedron. [Replay output](REPLAY.txt)
