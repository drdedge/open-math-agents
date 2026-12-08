# A half-turn orbit chain with its lowest plane at depth five

Consider the eleven-face half-turn case with one axial stable face and five paired orbits forming one path in the quotient blocker tree. Normalize the stable polar normal to the upward unit vector. If the fifth normal has the smallest axial component, the horizontal sections have strictly more negative than positive axial first moment. Thus the origin cannot be the volume centroid. The checker covers the full possible depth-five range 1/3 ≤ d ≤ 27/64, where −d is the fifth axial component. It also verifies the narrower range 7/20 ≤ d ≤ 27/64 using a separate monotonic-angle bound.

Run `python -IB replay.py` with Python 3 and a GCC- or Clang-compatible C++17 compiler. The driver imports the rational quarter-degree trigonometric bounds from the sibling rotational-rings package and compiles with signed overflow trapping. The full-range cover has 3,061 nodes, no unresolved boxes and a minimum rounded terminal bound of 1.000035. These bounds contradict the necessary upper limit one.

## Comparing the areas of two parallel sections

Let A(z) denote the horizontal section area at z. Write a paired normal as (horizontal component, bᵢ), let nᵢ be its length, and let θᵢ be its inclination from the upward axis. Its strip has half-width (1−bᵢz)/(nᵢ sin θᵢ). Let e be the greatest of zero and −bᵢ over i<5. At y=−s/d, with 0<s<1, and positive height 0<t<1 put

    p=(1+dt)/(1−s),       g=(1+et)/(1−es/d).

The fifth strip expands by p. All other strips expand by at most g, and g≤p. Let W(t) be the minimum half-width at t of the four other strips, and R(y) the smallest half-width at y among all five. Then

    A(t) ≤ A(y) p g cut(W(t)/(gR(y))),
    cut(a)=1−(1−min(1,a))²   for a≥0.

To see this, divide the section at t by g and keep a nonbottom strip attaining W(t)/g in its own orientation. At y impose that same strip in addition to all original strips. The disk about the axis of radius R(y) lies in the original section. For an origin-symmetric convex planar set with directional half-width h, the area remaining in a centered strip of half-width w≤h is at most 1−(1−w/h)² times its area. Indeed the outer part of each half contains a copy of that half scaled by 1−w/h about its extreme point. Here h≥R(y), proving the cut bound. After the cut, expand only the fifth strip by p/g, keeping the other constraints fixed. The area grows by at most p/g because the lengths of the parallel chords are symmetric and nonincreasing away from the axis. The enlarged intersection contains the divided section at t. Restoring its linear scale g gives the displayed estimate.

The root plane caps z at one. The fifth orbit prevents z<−1/d. Divide by the strictly positive moment ∫₀¹ tA(t)dt and integrate the inequality on s. A body centered at zero must satisfy

    (1/d²) ∫₀¹ s(1−s) /
      [∫₀¹ t(1+dt) g cut(W(t)/(gR(−s/d))) dt] ds ≤ 1.

## Angle and magnitude enclosures

Set θ₀=0 and θ₆=π. The six signed differences αᵢ=θᵢ−θᵢ₋₁ sum to π. Replacing a paired representative by its half-turn preserves inclination. The blocker inequalities imply nᵢ ≤ nᵢ₋₁ cos αᵢ for i≤5, and d=n₅ cos α₆. In particular |αᵢ|<π/2. The centroid asymmetry inclusion for the polar requires d≥1/3, and Jensen on the six increments gives d≤cos(π/6)⁶=27/64. If one α is fixed at a, the product is at most cos(a)cos((π−a)/5)⁵. Its logarithmic derivative is tan((π−a)/5)−tan(a), so it increases up to π/6 and decreases afterwards. For a≥65° or a≤−65° that bound is below 1/3, as is already seen at 65°; cos(65°)cos(23°)⁵<1/3. In upper-band mode any a≤0 also forces product ≤cos(36°)⁵<7/20. Full-band mode allows signed increments throughout. Every nonbottom negative axial magnitude is bounded by cos(36°)⁵ < 346600/10⁶ by the same Jensen argument on its at-most-four-edge path. The angle inequalities are checked against the outward cosine table.

The main boxes use θ₄ and d, with an optional split on θ₂. For each index i separately enumerate a mesh of subintervals of θᵢ. Insert the available anchors into the ordered sequence (0,i,4,6) or (0,2,i,4,6), suppressing duplicate indices. For a segment of length m between consecutive anchors, Jensen bounds its cosine product by cos(δ/m)ᵐ, where δ is the smallest absolute distance between the two angle intervals. Upper-band mode may discard pairs ordered inconsistently; full-band mode uses either order. The products U and V of the resulting segment bounds before and after i satisfy

    nᵢ ≤ U,        1/nᵢ ≤ V/d,       d ≤ UV.

Discard any subinterval contradicting the last inequality. Each surviving index gives both lower and upper bounds for its strip. At y, for i<5 use the greater of (1/U+cos θᵢ·s/d)/sin θᵢ and (1−min(e, max(0,−U cos θᵢ))s/d)/(U sin θᵢ). For i=5 use (1−s)/(U sin θ₅). Taking minima over all applicable indices and angle subintervals gives a common lower bound R. At t use the upper (V/d−t cos θᵢ)/sin θᵢ for each nonbottom strip, taking its worst over that index's admissible intervals and then the best of the four indices. This produces an upper bound for W.

## Rational integration and arithmetic

There are 80 equal s intervals and three equal t intervals. In each s interval use a common lower bound for R and its right endpoint to upper-bound the factor 1/(1−es/d). If e/d may equal one, the full-range checker can omit the last s interval, whose contribution is nonnegative. For a fixed s and fixed lower radius R, the relevant function of two nonnegative quantities is

    F(g,z)=g−max(0,g−z)²/g,      z=W/R.

It is jointly concave and increasing in each argument: the subtracted term is the perspective of the convex function x↦max(0,1−x)². On a t interval replace the positive integration weight by t(1+d_hi t). Its exact mass and weighted mean τ are integrals of low-degree polynomials. The quantity g is affine in t at fixed s, while W is the minimum of affine functions and hence concave. Jensen therefore bounds the interval contribution from above by the mass times F evaluated at upper bounds for g(τ) and W(τ)/R. The checker integrates s(1−s) exactly on each s interval before rounding down and dividing by the upper denominator. It divides their sum by d_hi² to obtain the proved lower bound.

The fixed-point unit is one millionth. Every signed multiplication and division serving as an upper or lower bound rounds in the indicated direction. A strip with unavailable finite upper radius falls back to the unconditional F≤g. A nonpositive first lower-radius formula is replaced by zero before taking a positive denominator. Signed 64-bit arithmetic suffices except for the explicit squared difference in F, which uses a signed 128-bit intermediate. In particular, on non-skipped slabs the scaled denominator of g is at least one, so the integer g is below 1.35×10¹². Each t mass is less than 10⁶; their products with g fit signed 64-bit. A nonsentinel strip upper bound is divided by R only when at most 10⁹, and the scaled numerator is then at most 10¹⁵. All candidate U and V are positive and at most 10⁶. All quadrature polynomial numerators before their last factor 10⁶ are below 10⁹. The final numerator masses total less than 10⁶ and every positive integer denominator is at least one. The program also requires assertions and traps signed overflow.

## Additional paired orbits of depth at most three

The shallow replay allows arbitrarily many further paired orbits at depths one through three while the main path ends at depth five and attains the lowest axial component. An extra orbit can increase the second-fastest width growth rate e to at most the greater of its prior bound and 1/4. It can also reduce the disk radius R used at negative heights. Every normal on an extra orbit of inclination θ has length n≤cos(θ/3)³ by Jensen on its path, padding with zero angles up to depth three. Its strip therefore admits a disk of radius at least max(0,1/cos(θ/3)³+t cos θ)/sin θ at height −t. The verifier minimizes an outward enclosure of this radius over the whole quarter-degree angular grid and the relevant height intervals of width 1/100. The height t is at most three because d≥1/3. The upper section can only shrink under additional strips, so the old upper-width test still applies. This certifies the corresponding depth-five-minimizer cases also for thirteen faces.
