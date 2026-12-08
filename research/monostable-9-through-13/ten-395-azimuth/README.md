# The two arms of ten-face tree 395 point in opposite horizontal directions

Normalize the root polar normal to a unit vector `u=a₀`, and write each polar normal as `aᵢ=zᵢu+bᵢ` with horizontal part `bᵢ`. The branches of canonical tree 395 are 0–1–2–3 and 0–4–5–6–7, with leaves 8 and 9 both blocked by 7. In every realization by a nondegenerate homogeneous monostable convex polyhedron,

    b₆·b₇ > 0,     b₃·b₇ < −(2/35) |b₇|.

Thus the horizontal projections of the two depth-three normals have strictly opposite signs along the horizontal direction of their depth-four neighbor on the long arm. The inequality leaves the tree open. [Canonical parent arrays](../ten-physical-mass/parents.json)

## A tilt determined by the long arm

For a child `a` with blocker `p`, the strict inequality `a·p>|a|²` puts `a` in the open ball of radius `|p|/2` about `p/2`. It also gives `|a|/|p|<cos θ` for the angle θ between their directions. Along a path from the unit root, multiplication and concavity of log cosine give a norm bound `cos(θ/d)^d` at depth d and inclination θ to the root. For a positive projection onto a target direction, append the angle to that direction as the final cosine. The sum of these angles is at least the root-to-target angle. Padding with zero angles permits a common depth bound. In particular, every depth at most three has `−zᵢ≤cos(π/4)^4=1/4`.

At the volume centroid there are nonnegative weights μᵢ of sum one with `Σμᵢaᵢ=−u/3` and `μᵢ≤10/27`. These are the cone volume fractions times the respective facet averages of the root slack `1−u·x`. The divergence identity gives the representation and the first-moment facet bound gives the cap. Hence at least one of 7, 8 and 9 has `zᵢ≤−1/3`, and `n=|a₇|≥1/3` by norm increase toward the root. [Facet cap and its hypotheses](../ten-physical-roots/derivations/facet-cap.md) · [Opposite-root weights](../ten-physical-mass/README.md)

If `b₆·b₇≤0`, the blocker inequality for 7 gives `n²<z₆z₇`. For `z₇≤0` its right side is at most `n/4` since `z₆≥−1/4`. For `z₇>0` a leaf must have height at most −1/3. The blocker ball about `a₇/2` then gives `z₇<n−2/3`. Since `z₆≤1`, this would imply `n²<n−2/3`, which is impossible. Thus `b₆·b₇>0`.

Put `E=b₇/|b₇|`, `w=−u−E/2` and `L=|w|=√5/2`. For every normal of depth at most two the tilted support `w·aᵢ` is below 553/2000. Indeed if β is the angle from u to w, the three-cosine bound gives at most `L cos(β/3)^3`. The triple-angle identity, `cos β=−1/L`, and monotonicity of `4x³−3x` for `x≥1/2` give `cos(β/3)<251/400`. For 6, the sign just established gives `w·a₆≤1/4`.

Let θ be the inclination of 7, `q=tan(θ/4)∈[0,1]`, `D=(1+q²)²`, and `N=−1−2q+6q²+2q³−q⁴`. The depth-four bound gives `n≤1/D`. Its support per unit length `−cos θ−sin θ/2` equals `N/D`. Thus the support of 7 is at most `max(0,N/D²)`. Each of its two children is in the same blocker ball, so each support is at most `(N+LD)/(2D²)`. The numerator in the child bound is nonnegative by Cauchy–Schwarz. For all `0≤q≤1` the two bounds are respectively below 27/100 and 705/2000. The replay checks polynomial positivity on five and ten closed subintervals with rational coefficients, using `L<11181/10000`.

## How much the short arm must contribute

The centroid representation gives `Σμᵢ(w·aᵢ)=1/3`. The two leaves together have weight at most 20/27 and each has support strictly below 705/2000. All other supports except that of 3 are strictly below 39/140. If 3 also had support at most 39/140, the average would be strictly below

    (20/27)(705/2000) + (7/27)(39/140) = 1/3.

Therefore `w·a₃>39/140`. Combining this with `−z₃≤1/4` gives `E·b₃<2(1/4−39/140)=−2/35`. The argument permits ties between the lowest leaves and uses no assumption about which is lower.

An absolute bound follows in the same normalization. If `z₇≤0`, its inclination satisfies `π/2≤θ≤4 arccos(3^(−1/4))` since `n≥1/3`. The cosine at the upper endpoint is `11/3−8/√3>−953/1000`, so `sin θ>3/10` and `|b₇|>1/10`. If `z₇>0`, the blocker-ball bound `n−z₇>2/3` gives `|b₇|=√((n−z₇)(n+z₇))>2/3`. In particular `b₃·b₇<−1/175`.

## Three sibling leaves on tree 349

Tree 349 has short arm 0–1–2 and long arm 0–3–4–5–6. Its three depth-five leaves 7, 8 and 9 all have parent 6. Use the same root normalization and define `E=b₆/|b₆|` and `w=−u−E/2` for this tree. Every physical root-opposite representation by the nonnegative centroid weights above satisfies

    w·aⱼ > 39/140 and μⱼ > 29/4104 for each j in {7,8,9},
    μ₇ + μ₈ + μ₉ > 341/456.

The proof uses a single set of root-opposite barycentric weights of total one, with each at most 10/27. These bounds concern the slack-weighted masses μ. Exactly one depth-three vertex occurs, namely 5. Apply the predecessor argument to 5 and 6 in place of 6 and 7, giving `b₅·b₆>0`. Indeed the root-opposite representation forces 6 or one of its children to reach `z≤−1/3`, and `−z₅≤1/4` as before. Thus 5 has tilted support at most 1/4, 6 has support below 27/100, and all depth-zero through depth-two vertices have support below 553/2000. Each leaf has support below 705/2000 by the same ball estimate for parent 6.

Fix any one of the three leaves. If its support were at most 39/140, only its two siblings could exceed this value, and their total weight is at most 20/27. The preceding weighted average would again fall strictly below 1/3. This proves the strict support bound for each leaf, including ties. For the total mass `M=μ₇+μ₈+μ₉`, the support bounds give

    1/3 < (1−M)(553/2000) + M(705/2000).

Solving gives `M>341/456`. Subtracting the maximum total weight 20/27 of the other two leaves then gives the individual lower bound. Tree 349 remains open under these constraints.

Run `python -IBS replay.py` to check the rational support and threshold inequalities.

## Height of the three leaves' common parent on tree 349

With the root again of unit length, the common parent at label 6 satisfies −z₆>5/16, |b₆|>13/100 and |a₆|>5/14. Take E=b₆/|b₆| and w=−u−tE with t=16/25. The tilted support of any normal at depth at most two is below 1/3. To check the constant, put L=√(1+t²) and let β be the angle between u and w. The three-cosine estimate gives at most L cos³(β/3). This expression strictly increases with t≥0, since L increases and β decreases. At t²=100/243 the exact value is 1/3, as follows by taking cos(β/3)=√(3/7) in the triple-angle identity. At the depth-three label 5 and at label 6 the horizontal projections onto E are positive. Their tilted supports can only decrease from the t=1/2 bounds above, both smaller than 1/3. Because the root-slack mixture has tilted support 1/3, at least one of the three leaves has tilted support ≥1/3.

Let n=|a₆|, θ its inclination to the root, q=tan(θ/4), D=(1+q²)², C=1−6q²+q⁴ and B=4q(1−q²). Then n≤1/D, cos θ=C/D and sin θ=B/D. Put H=(11873/10000)D−C−tB, using a strict rational upper bound on L. The open blocker ball of parent 6 gives a leaf support strictly smaller than nH/(2D). Hence 3H>2D² and n>2D/(3H). On 163 rational intervals covering 0≤q≤1, the verifier either rules out 3H>2D² or proves

    77/125 < q < 821/1000,
    −2C > (5/16)3H,    2B > (13/100)3H,    2D > (5/14)3H.

Multiplying the resulting positive norm bound by −C/D and B/D gives the claimed component bounds. Run `python -IBS trunk_349.py` for this calculation.
