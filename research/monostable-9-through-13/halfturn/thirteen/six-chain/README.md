# The location of the lowest normal on the six-link path

Write −d for the smallest component of a polar normal on the rotation axis, with the upper axial face normalized to z=1. A thirteen-face half-turn monostable polyhedron on the single chain 7719 must attain this minimum strictly on the sixth orbit. Its magnitude satisfies 0.349<d<0.481. The depth-six configuration in this open range remains unresolved.

The [depth-four comparison](../DEPTH-FOUR.md) already excludes a minimum at depths up to four. Suppose orbit five attains the minimum, including a possible tie. The first five orbits form a minimizing path. The extra sixth orbit is blocked directly by the fifth. If the fifth has inclination in I and length at most U, then a sixth normal at inclination α has length at most U cos(dist(α,I)). Its length is also at most cos(α/6)⁶. The verifier includes this extra strip in the negative-height disk bound and retains the first four strips for the positive-height cut. For the second-fastest growth coefficient e it takes the greatest downward component permitted on the first four path orbits and the extra sixth orbit, further bounded by d. The [two-section moment comparison](../unequal-fork/README.md) then excludes the full possible range through the depth-five upper bound 27/64.

If orbit six alone attains the minimum, there is no extra strip. The path now has six normal-to-normal inclination differences and a final angle to the downward vertical. The same checked tangent and interval product bounds apply to all seven angles. Orbits one through five give the upper strip width, and all six give the lower disk radius. The second-fastest growth rate is at most cos(π/6)⁶=27/64 by the depth-five bound. The section comparison excludes d≤0.349. From 0.347 onward the [expanded strip and positive-moment allocation](ALLOCATION.md) sharpen the bound across 64 negative-height and eight positive-height slices. The [orientation and inclination cover](../phase-band/README.md) excludes d≥0.481. A separate [direct polyhedron integration](../endpoint/README.md) excludes d≥0.48190.

Run `python -IB replay.py` for the depth-five and low depth-six intervals. [Replay transcript](REPLAY.txt)

## Exact area with the strip directions retained

For the remaining chain, an auxiliary horizontal coordinate system reduces the number of free strip directions. Choose an x-axis on which every nonzero horizontal normal has a nonzero projection. Reverse a representative from each pair if necessary so that its x coefficient is positive. Divide its strip inequality by this coefficient. A common shear and positive transverse rescaling arrange that the smallest slope mᵢ is zero and the largest is one. At least two slopes are distinct because the original body is bounded. The horizontal area changes by one constant at every axial height, so the sign of the axial volume moment is preserved. The blocker inequalities themselves are evaluated in the physical Euclidean metric.

At a fixed height z let the six strips be |x+mᵢy|≤rᵢ(z), with all widths nonnegative. For y≥0 the common x interval is the intersection of six intervals centered at −mᵢy. Subtract its greatest lower endpoint from its least upper endpoint and take the positive part. Central symmetry then gives its area as

    A(z) = 2 ∫₀^∞ max(0, minᵢⱼ (rᵢ(z)+rⱼ(z)−|mᵢ−mⱼ|y)) dy.

If a width is negative the section is empty. Fixing which strips attain slopes zero and one leaves four free slope positions. The integrand is piecewise linear. This provides a starting point for a phase-sensitive check in the unresolved interval.
