# Two terminal children of a depth-four orbit

The thirteen-face half-turn tree with quotient parents (0,1,2,3,4,4), canonical label 7717, cannot occur at the volume centroid. This checker excludes a minimum axial coefficient −d at either depth-five terminal over the full interval 1/3 ≤ d ≤ 27/64. The separate [depth-four replay](../DEPTH-FOUR.md) excludes a minimum at depth four, including ties. Depths at most three have downward axial magnitude at most 1/4.

Run `python -IB replay.py` with standard Python and a GCC- or Clang-compatible C++17 compiler. The checker starts the cover on seven adjacent closed intervals, using the rational cosine enclosures of rotational-rings. REPLAY.txt reports the complete subdivisions. Every feasible box must yield a strict excess above one. Assertions are required and signed integer overflow is trapped.

## Shared-parent constraint

Normalize the axial root support to one. Let θᵢ be the inclination of the ith orbit on a root-to-terminal path and nᵢ the normal length. Put θ₀=0 and θ₆=π. Blockers give nᵢ ≤ nᵢ₋₁ cos(θᵢ−θᵢ₋₁), and the chosen terminal reaches d = n₅ cos(π−θ₅). All individual angular increments lie in (−π/2,π/2); signed inclination changes and arbitrary azimuths are permitted. Centroid asymmetry and Jensen give 1/3 ≤ d ≤ cos(π/6)⁶ = 27/64.

Every additional terminal q has a representative blocked by the same fourth-level normal p₄. Its length and inclination satisfy |q| ≤ n₄ cos(θ_q−θ₄) because q lies in the ball with diameter [0,p₄]. Also q_z ≥ −d. If U is an upper bound for |q| on an inclination interval, then the half-width of its strip at height −s/d is at least

    max( (1/U + (s/d) cos θ_q)/sin θ_q,
         (1−s min(1,max(0,−U cos θ_q)/d))/(U sin θ_q) ).

The first term is needed only when positive. The second uses q_z ≥ −d and the same length bound. This test covers the deepest terminal itself as well. The program takes a lower bound valid for every possible inclination of an extra child, in addition to the four nonterminal strips, giving a common disk radius R(s) in the negative section. A normal with vanishing horizontal component can be treated by a limit; all nonaxial orbits have nonzero horizontal component.

The shared-parent bound is sharpened by distinguishing the two terminal orbits. Write f=max(0,−q_z)/d for the terminal other than the one attaining −d. When the unconditional test fails, enumerate f in [0,0.85], [0.85,0.97], and [0.97,1]. In a bin [l,h], either terminal must be capable of reaching ld if l>0, so an inclination cell with max(0,−q_z)<ld is impossible. A cell that cannot reach d belongs only to the second terminal and satisfies max(0,−q_z)≤hd. In that cell, if cos θ_q<0, its horizontal magnitude is at most hd sin θ_q/(−cos θ_q). Every cell also retains the bound U sin θ_q from the ball. Ties are included in the final bin.

## Section area and the two Jensen bounds

Use the [two-slice area comparison](../../upper-band/README.md). Write e for the largest of zero and the downward axial magnitudes of the four ancestors and the second terminal. Thus e≤d, and the extra terminal contributes at most hd when its bin is [l,h]. Write W(t) for the least half-width of the four nonterminal strips at positive height t, and g=(1+et)/(1−es/d). The volume centroid condition requires

    (1/d²) ∫₀¹ s(1−s) /
        [∫₀¹ t(1+dt) F(g,W(t)/R(s)) dt] ds ≤ 1,

where F(g,z)=g−max(0,g−z)²/g is increasing and jointly concave. The original section area comparison uses the true least strip radius R(s); it remains valid when that radius is bounded from below. Explicitly, after dividing the positive section by g, only the deepest strip needs to grow relative to the negative section. Its required width factor is p/g, where p=(1+dt)/(1−s). Before expanding it, impose the centered nonbottom strip of half-width W(t)/g and use the disk radius R(s) to bound the area surviving this cut. Expanding the deepest strip grows the area by at most p/g because central parallel chords decrease in length away from the axis. Restoring scale g gives the comparison pF(g,W/R). Its factor p accounts for the positive weight t(1+dt) and the negative weight s(1−s).

There are four equal positive t bins. On each integrate t(1+d_hi t) exactly and bound the inner integral by its mass times F at the weighted mean of t. This follows by concavity of F, affinity of g in t, and concavity of W(t), the minimum of affine widths. There are 32 equal s bins. The true negative least radius is a concave positive function of s on [0,1), since it too is a minimum of affine widths. Thus 1/R(s) and 1/(1−es/d) are convex. On each s bin, their weighted means for density s(1−s) are bounded above by the same weighted means of the chords joining upper bounds at the endpoints. The implementation evaluates the exact polynomial integrals defining these weights. Apply Jensen to the convex reciprocal of the positive denominator, then to the jointly concave F inside its weighted mean. This bounds each bin's contribution below by its mass divided by the upper averaged denominator. A bin adjoining a zero lower radius or a zero denominator for the chord bound contributes the trivial lower bound zero.

## Cumulative-angle boxes and product bounds

The split variables are d and the first four cumulative inclinations. Independent meshes for a single orbit additionally cover its whole admissible angle interval. Prefix and suffix products U and V bound nᵢ and d/nᵢ respectively from above. The necessary inequality d≤UV eliminates infeasible subintervals. Unions of the surviving intervals permit contracting an entire angle box or its upper d endpoint without losing feasible paths. The program uses the positive quadrature weight with the pre-contraction upper d if contraction occurs during an integration test, which remains an upper weight. A global upper bound for n₄ and the hull of the remaining θ₄ cells control every terminal by the diameter-ball inequality. Subdividing a cumulative-angle box or d uses closed children covering the entire parent.

For any group of consecutive increments the checker bounds their cosine product through the cumulative-angle intervals by a piecewise-linear reference path in tangent.inc. The path starts from a fixed angle and can be traversed backwards for a suffix. From its current point intersect the intervals of slopes capable of meeting successive angle boxes. When the next interval lies above that intersection, go to the earlier upper endpoint limiting the slope. When it lies below, go to the earlier lower endpoint. If the remaining intervals admit one common slope, choose the admissible slope nearest zero and go to its limiting endpoint (or finish horizontally).

The proof checks the path itself. Every intermediate angle must belong to its own interval, a slope increase must occur at an upper endpoint, and a decrease at a lower endpoint. At a free final angle a positive last slope must end at the lower endpoint, and a negative last slope at the upper endpoint. All these assertions use integer comparisons on rational slopes. Let βⱼ be the reference increment, and δⱼ the difference between the actual and reference cumulative angles. Concavity gives

    log cos αⱼ ≤ log cos βⱼ − tan βⱼ (δⱼ₊₁−δⱼ).

After summing, the coefficient of an interior δⱼ is tan βⱼ−tan βⱼ₋₁. At an upper endpoint δⱼ≤0 and a slope increase makes the coefficient nonnegative. The analogous product is also nonpositive at a slope decrease or at the final endpoint. The initial angle is fixed. Thus the reference cosine product is an upper bound. When a reference step is outside (−π/2,π/2), the checker either proves infeasibility from the absolute separation of two angle intervals or uses the trivial product bound one.

The meshed cumulative angles are in quarter degrees; a reference slope can be a rational fraction of one mesh unit. To upper-bound its cosine, apply the cosine tangent at the lower mesh point for the absolute slope. The correction uses 0.004363 radians as a lower bound per quarter degree, a lower bound on its sine, and an upper bound on its cosine. Prefix magnitudes, suffix products, upper positive radii and upper integral denominators round upward whenever they serve as upper bounds, with the opposite rounding for lower bounds. Upper-width sentinels fall back to F≤g. The potentially large square in F uses a signed 128-bit intermediate. Every remaining signed arithmetic operation is overflow-trapped in the replay. Floating-point comparisons only select a split coordinate; both children cover the parent.
