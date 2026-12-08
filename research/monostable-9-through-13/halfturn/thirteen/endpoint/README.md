# An upper endpoint for six paired side orbits

Let d be the largest downward axial component of the polar side normals, with the vertical polar root normalized to unit length. A thirteen-face homogeneous monostable polyhedron with half-turn symmetry must have d<48191/100000. This excludes an interval below the unconstrained product upper bound cos(π/7)⁷≈0.481912834. The independent replay allows arbitrary relative azimuths of the side pairs.

Suppose d≥48191/100000. The depth-five angular bound 27/64 forces the minimizing orbit to have depth six. With six nonroot orbits the quotient tree must be a single path. Write nᵢ for the length of its ith polar normal, αᵢ for its inclination from the upward axis, θ₁,…,θ₆ for the actual spherical distances between successive directions, and θ₇ for the distance from the last direction to the downward axis. Then nᵢ≤nᵢ₋₁ cos θᵢ and d=n₆ cos θ₇. Jensen's inequality for log cos gives d≤M=cos(π/7)⁷. On each prefix and suffix it gives

    nᵢ ≤ cos(αᵢ/i)ⁱ,    d ≤ nᵢ cos((π−αᵢ)/(7−i))^(7−i).

Put θ*=π/7, E=Σθⱼ−π≥0, and δ=M/D−1, with D=48191/100000. Since the second derivative of log cos is at most −1, its tangent inequality with quadratic remainder gives

    (tan θ*)E + ½ Σ(θⱼ−θ*)² ≤ log(M/D) ≤ δ.

If the seven steps have mean μ, Cauchy–Schwarz on the zero-sum deviations gives |Σⱼ₌₁ⁱ(θⱼ−μ)|²≤2δi(7−i)/7. The spherical triangle inequality gives Σⱼ₌₁ⁱ θⱼ−E≤αᵢ≤Σⱼ₌₁ⁱ θⱼ. Consequently |αᵢ−iθ*|≤sqrt(2δi(7−i)/7)+δ/tan θ*. The checker uses this bound and the prefix and suffix product inequalities in inclination bins of 1/32 degree.

Orient the horizontal x direction along the first polar normal. If φᵢ is a later normal's relative azimuth and γ its spherical distance from the first direction, then

    αᵢ−α₁ ≤ γ ≤ Σⱼ₌₂ⁱ θⱼ ≤ αᵢ−α₁+E.
    sin α₁ sin αᵢ(1−cos φᵢ) = cos(αᵢ−α₁)−cos γ ≤ E.

Take the longitudinal coefficient Aᵢ to be one half the x component, a common positive coordinate scaling. For i>1 it belongs to [nᵢsin αᵢ/2−2nᵢδ/tan θ*, nᵢsin αᵢ/2], since sin α₁>1/4 throughout the accepted bins. The first coefficient needs no azimuth correction. The axial coefficient is Bᵢ=nᵢcos αᵢ. All enclosures are rational; the cosine table uses outward Taylor estimates and π is bracketed using Machin's identity.

## Full-volume certificate

A common y-scale sets max |qᵢ|=1 for the transverse coefficients, and a reflection makes one maximizing coefficient positive. The first coefficient q₁ is zero. At least one other coefficient is nonzero, since otherwise the body is unbounded. The resulting polar inequalities are |Aᵢx+qᵢy|≤1−Bᵢz and z≤1. The certificate allows every qᵢ in [−1,1], subject only to q₁=0 and an anchor equal to one. Scaling the two horizontal coordinates multiplies both signed moments by the same positive constant.

By half-turn symmetry integrate over x≥0 and both signs of y. Use nonnegative coordinates x, |y| and |z|. For the positive side each signed inequality uses its smallest possible coefficient on each coordinate; this gives an outer polytope. For the negative side take the largest coefficients, producing an inner polytope. The positive region is contained in x≤12, |y|≤12: the first strip bounds x<8, and the unit transverse anchor together with |Aᵢ|<1, |Bᵢ|≤1 and z≤1 gives |y|≤10. On the negative side these horizontal cutoffs and the height cutoff |z|≤5/2 may safely discard material.

The program enumerates exact homogeneous intersections of triples of the bounding planes, retaining precisely the feasible intersections. On each supporting plane it projects away a nonzero normal coordinate, forms the exact convex hull of the projected vertices, and triangulates the face. Identical oriented planes are deduplicated. Joining each boundary triangle to the origin gives its absolute first moment as |det(a,b,c)|(a_z+b_z+c_z)/24 in nonnegative height coordinates. The coordinate-plane faces contribute zero. Each rational vertex coordinate is enclosed in consecutive multiples of 10⁻⁶, and every signed determinant term and height sum is bounded outwards with integer arithmetic. A strict comparison between the outer positive and inner negative moments excludes a transverse parameter box. Otherwise the widest free transverse coordinate is bisected.

Run `python -IBS replay.py` using a C++17 compiler. The output covers five anchor choices with 4,447 branch nodes and 2,226 strict moment leaves.
