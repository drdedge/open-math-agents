# Two terminal children of a depth-four orbit

For the half-turn tree with quotient parents (0,1,2,3,4,4), label 7717 in the six-orbit list, assume that the lowest axial coefficient is attained by a terminal child and write it as −d. The exact verifier excludes both 1/3 ≤ d ≤ 7/20 and 21/50 ≤ d ≤ 27/64. Any surviving terminal-minimum configuration therefore has 0.35 < d < 0.42. These two endpoint tests also allow arbitrarily many terminal orbits with the same parent. The remaining interval is outside the coverage of this package.

Run `python -IB replay.py` with standard Python and a GCC- or Clang-compatible C++17 compiler. Both covers use the rational cosine enclosures of rotational-rings. REPLAY.txt reports the complete subdivisions. Assertions are required and signed integer overflow is trapped.

## Shared-parent constraint

Normalize the axial root support to one. Let θᵢ be the inclination of the ith orbit on a root-to-terminal path and nᵢ the normal length. Put θ₀=0 and θ₆=π. Blockers give nᵢ ≤ nᵢ₋₁ cos(θᵢ−θᵢ₋₁), and the chosen terminal reaches d = n₅ cos(π−θ₅). All individual angular increments lie in (−π/2,π/2); signed inclination changes and arbitrary azimuths are permitted. Centroid asymmetry and Jensen give 1/3 ≤ d ≤ cos(π/6)⁶ = 27/64.

Every additional terminal q has a representative blocked by the same fourth-level normal p₄. Its length and inclination satisfy |q| ≤ n₄ cos(θ_q−θ₄) because q lies in the ball with diameter [0,p₄]. Also q_z ≥ −d. If U is an upper bound for |q| on an inclination interval, then the half-width of its strip at height −s/d is at least

    max( (1/U + (s/d) cos θ_q)/sin θ_q,
         (1−s min(1,max(0,−U cos θ_q)/d))/(U sin θ_q) ).

The first term is needed only when positive. The second uses q_z ≥ −d and the same length bound. This test covers the deepest terminal itself as well. The program takes a lower bound valid for every possible inclination of an extra child, in addition to the four nonterminal strips, giving a common disk radius R(s) in the negative section. A normal with vanishing horizontal component can be treated by a limit; all nonaxial orbits have nonzero horizontal component.

## Section area and the two Jensen bounds

The area comparison in ../../upper-band applies with e=d, because every axial component is ≥ −d. Write W(t) for the least half-width of the four nonterminal strips at positive height t, and g=(1+dt)/(1−s). The volume centroid condition requires

    (1/d²) ∫₀¹ s(1−s) /
        [∫₀¹ t(1+dt) F(g,W(t)/R(s)) dt] ds ≤ 1,

where F(g,z)=g−max(0,g−z)²/g is increasing and jointly concave. The original section area comparison uses the true least strip radius R(s); it remains valid when that radius is bounded from below. Explicitly, all positive strip widths are at most g times their negative widths. After dividing by g the positive section lies inside the negative section cut by a centered strip of half-width W(t)/g. Each outer half of the negative symmetric section contains a copy, scaled by 1−min(1,W(t)/(gR(s))), of its corresponding half. The resulting upper area ratio is gF(g,W(t)/R(s)).

There are four equal positive t bins. On each integrate t(1+d_hi t) exactly and bound the inner integral by its mass times F at the weighted mean of t. This follows by concavity of F, affinity of g in t, and concavity of W(t), the minimum of affine widths. There are 32 equal s bins. The true negative least radius is a concave positive function of s on [0,1), since it too is a minimum of affine widths. Thus 1/R(s) and 1/(1−s) are convex. On each s bin, their weighted means for density s(1−s) are bounded above by the same weighted means of the chords joining upper bounds at the endpoints. The implementation evaluates the exact polynomial integrals defining these weights. Apply Jensen to the convex reciprocal of the positive denominator, then to the jointly concave F inside its weighted mean. This bounds each bin's contribution below by its mass divided by the upper averaged denominator. The final nonnegative s bin may be dropped.

## Cumulative-angle boxes and product bounds

The split variables are d and the first four cumulative inclinations. Independent meshes for a single orbit additionally cover its whole admissible angle interval. Prefix and suffix products U and V bound nᵢ and d/nᵢ respectively from above. The necessary inequality d≤UV eliminates infeasible subintervals. Unions of the surviving intervals permit contracting an entire angle box or its upper d endpoint without losing feasible paths. The program uses the positive quadrature weight with the pre-contraction upper d if contraction occurs during an integration test, which remains an upper weight. A global upper bound for n₄ and the hull of the remaining θ₄ cells control every terminal by the diameter-ball inequality. Subdividing a cumulative-angle box or d uses closed children covering the entire parent.

For a consecutive group of m signed angular increments with total in an interval, Jensen bounds the product by cos(δ/m)ᵐ, where δ is the distance of that interval from zero. Dynamic programming takes the best product of these upper bounds over partitions at intermediate orbit indices. The auxiliary tangent.inc supplies a second bound retaining correlations between neighboring increments. Choose reference inclinations rⱼ inside the current intervals, put βⱼ=rⱼ₊₁−rⱼ, and δⱼ=θⱼ−rⱼ. The cosine tangent inequality throughout (−π/2,π/2) gives

    cos(θⱼ₊₁−θⱼ)/cos βⱼ ≤ 1 − tan βⱼ (δⱼ₊₁−δⱼ).

Apply the arithmetic–geometric mean inequality to the positive ratios. Summing the right sides makes the coefficient of each interior δⱼ a difference of consecutive reference tangents. Maximizing this linear sum over the inclination box gives a certified multiplicative correction to ∏ cos βⱼ. The reference need not optimize anything; choosing integer quarter-degree points near local midpoints just tightens the result. A reference near a right angle falls back to the trivial bound one.

The fixed-point unit is 10⁻⁶. All upper and lower multiplications, divisions, and tabulated trigonometric functions round outward. The angular correction uses 0.004364 radians as an upper bound per quarter degree after its nonnegative maximization. Candidate sine lower bounds of zero skip the corresponding upper-width improvement. Large upper widths likewise fall back to F≤g. The last s bin is omitted, so the maximum g used is below 50; in particular its squared scaled value fits signed 64-bit arithmetic. Floating-point numbers occur only in the choice of which box coordinate to subdivide. Each resulting leaf requires an exact integer strict inequality or an empty feasible angle interval.
