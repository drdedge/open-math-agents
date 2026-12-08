# Axial exclusion using every transverse strip orientation

For the thirteen-face half-turn case the only possible quotient is a six-link path with the sixth polar normal strictly lowest. Write its axial component as −d, with the root unit normal pointing upward. The full replay excludes 0.481≤d≤cos(π/7)⁷. Its 380 angular leaves contain 397,064 closed transverse slope boxes. It uses inequalities valid for every set of six normals satisfying the path constraints. The domains from the [depth and topology reductions](../README.md) apply throughout.

Run `python -IB replay.py` in this directory with Python, NumPy and a C++17 compiler. The recorded subdivisions contain angle cut points only. The verifier recalculates each angle enclosure, splits both ways, and compares exact integer moment bounds for every remaining transverse slope box. [Replay totals](REPLAY.txt)

## Inclination and longitudinal coefficient enclosures

Let the normals have lengths nᵢ and inclinations αᵢ, with α₀=0 and α₇=π. Choose orbit representatives along the path satisfying the blocker inequality, and let θᵢ be the spherical angle between consecutive representatives, including the last spherical angle to the downward vertical. Then nᵢ≤nᵢ₋₁ cos θᵢ and d=n₆ cos θ₇. Each θᵢ is acute. The sum of the spherical angles is at least π, and θᵢ≥|αᵢ−αᵢ₋₁|. A segment of k steps with an inclination displacement of magnitude at least x has cosine product at most cos(x/k)ᵏ, by concavity of log cos. Applying this to segments ending or starting at the tested inclination bin gives nᵢ≤U and 1/nᵢ≤V/d. For the sixth orbit its exact axial component also gives an upper bound on n₆.

Put M=cos(π/7)⁷ and let D be the lower endpoint for d. For the signed inclination steps βᵢ=αᵢ−αᵢ₋₁, the second derivative of −log cos is at least one. The linear terms cancel on summing the tangent inequalities at π/7 because Σβᵢ=π. Consequently

    ½ Σ(βᵢ−π/7)² ≤ log(M/D) ≤ M/D−1.

For two constrained inclinations of indices i<j, Cauchy–Schwarz gives the contribution of that segment to the sum of squares as at least the squared difference of their deviations αₖ−kπ/7 divided by j−i. The code sums these lower bounds over disjoint segments of consecutive constrained inclinations, including indices zero and seven. It uses the minimum distance between the two closed deviation intervals. This test and the prefix/suffix product tests prune angular cells. The angular grid has 32 cells per degree. Every angle subdivision covers the full range from the least feasible cell endpoint to the greatest.

Orient the physical horizontal x-axis along the horizontal projection of the third normal. Denote by φᵢ the relative azimuth of orbit i. In this chart its longitudinal coefficient is nᵢ sin αᵢ cos φᵢ. The spherical excess E=Σθᵢ−π obeys E≤(M/D−1)cot(π/7), by the tangent bound on log cos for the actual θᵢ. The spherical distance γ between orbit i and orbit three exceeds their inclination difference in absolute value by at most E, by the spherical triangle inequality on the three segments of the path. If x=|αᵢ−α₃|, the cosine formula and Taylor's theorem give

    sin α₃ sin αᵢ (1−cos φᵢ) = cos x−cos γ ≤ sin(x)E+E²/2.

Subtract this loss divided by a lower bound for sin α₃ from the lower bound for sin αᵢ. The result is a strictly positive lower bound for sin αᵢ cos φᵢ. Its upper bound is sin αᵢ. The reference normal itself has zero azimuth.

## Strip widths and signed moments

In the chart above, the halfwidth is (1/nᵢ−z cos αᵢ)/(sin αᵢ cos φᵢ). On positive height slabs the upper numerator uses V/D and the lower bound on the cosine. On negative slabs z=−s/d the lower numerator uses 1/U and a lower bound on (s/d)cos αᵢ. Every axial component is at least −d, which gives a second lower bound (1−s)/(U sin αᵢ) on the negative halfwidth. Minimize negative lower widths and maximize positive upper widths over every feasible inclination bin separately for each orbit. There are 192 equal height bins on both t=z∈[0,1] and s=−dz∈[0,1].

A shear and rescaling of the transverse coordinate place the smallest and largest strip slopes at zero and one. Reversing its sign permits the 15 unordered choices of which two strips attain the extremes. These changes multiply all horizontal areas of a fixed body by the same constant. The [chord formula](../six-chain/README.md) expresses half the area at a given height as the integral over y≥0 of the positive part of the minimum of the 21 lines

    (rᵢ+rⱼ)−|mᵢ−mⱼ|y,      i≤j.

For positive slabs minimize the slope gap over each slope box to bound area above. For negative slabs maximize it to bound area below. The integral uses the lower envelope of these lines, sorted by slope and intersected by exact rational cross multiplication. Each linear segment is integrated as a trapezoid. Round each segment up for a positive bound or down for a negative bound. Weight the slab areas by 2k+1, proportional to the integral of t or s. A leaf closes only if the negative sum strictly exceeds the positive sum times the squared upper endpoint for d, accounting for the negative-side substitution. This contradicts zero axial first moment for the uniform volume centroid.

## Arithmetic

The width unit is 10⁻⁶. Rational Taylor bounds with a Machin enclosure of π supply the outward cosine table. Angle products, reciprocal norms, slab endpoints and azimuth corrections round outwards. The variance comparison uses an exact rational threshold and a common segment factor 420 divisible by every possible segment length. NumPy is used only for signed 64-bit integer arrays. The squared angular deviations after the integer degree conversion are below 81000² and their segment factors sum to at most 2940. The signed cosine times the height index and width scale has magnitude below 2×10¹⁴. Products of two fixed-point trigonometric bounds have magnitude at most 10¹².

The slope grid denominator is 128. The verifier enforces halfwidth bounds between zero and 200 million integer units. Every hull intersection has numerator of magnitude at most 400 million and a positive denominator at most 128. Products for ordering and for a common trapezoid denominator fit signed 64 bits. The final trapezoid product, and multiplication of either moment by a squared depth scale, use signed 128-bit integers. The two pinned slopes differ by 128 integer units, bounding the unscaled integration range by 400 million divided by 128. These bounds keep the rounded area sums and the 192-bin moment sums within signed 64 bits. The C++ build traps signed overflow and checks that each of the 15 slope trees closed.

For an independent check on a low-end angular cell, take the band 481000..481500 in millionths, the fifth inclination in [3986,4011] and the sixth in [4903,4910] in units of 1/32 degree. Recomputing the six positive upper and six negative lower widths in each slab and passing the table to the [GMP rational verifier](../six-chain/slopes/README.md) with `--radii 481500` closed all 15 choices of slope extrema in 611 nodes and 313 leaves. The fixed-width integer verifier returned the same counts. To run the complete partition with parallel independent slope tests, pass a worker count after the script name.
