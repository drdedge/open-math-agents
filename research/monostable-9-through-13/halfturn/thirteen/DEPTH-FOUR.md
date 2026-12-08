# Six paired orbits with a lowest normal at depth four

In every thirteen-face half-turn candidate, a downward-most polar normal cannot lie at depth four in its equivariant blocker tree. Consequently all five candidate trees of maximum depth four are excluded, without assumptions on azimuth or transverse aspect ratio. The replay includes ties for lowest axial component. Use `python -IBS depth_four.py` with a C++17 compiler.

Each quotient tree has six nonroot orbits. Doubling each branch at the root recovers the canonical thirteen-node tree. Of the 48 rooted seven-node quotient shapes, the basic angular and capped-root conditions leave the following eleven. Depth at most three gives downward component at most 1/4. With just one depth-four pair and no deeper orbit, the root cap of 2/5 per individual normal gives a downward projection at most (4/5)(7/20)+(1/5)(1/4)=33/100, less than 1/3. The replay regenerates these topologies and their indices among all 12,486 rooted thirteen-node trees.

| Maximum depth | Canonical index | Quotient parents |
|---|---:|---|
| 4 | 1120 | 0,0,2,3,4,4 |
| 4 | 7629 | 0,1,1,3,4,4 |
| 4 | 7692 | 0,1,2,2,4,4 |
| 4 | 7705 | 0,1,2,3,2,5 |
| 4 | 7710 | 0,1,2,3,3,3 |
| 5 | 1122 | 0,0,2,3,4,5 |
| 5 | 7642 | 0,1,1,3,4,5 |
| 5 | 7699 | 0,1,2,2,4,5 |
| 5 | 7714 | 0,1,2,3,3,5 |
| 5 | 7717 | 0,1,2,3,4,4 |
| 6 | 7719 | 0,1,2,3,4,5 |

## Bounds for the extra orbits

Fix a chain p₀,…,p₄ ending in a lowest normal. Write nᵢ=|pᵢ|, θᵢ for inclination from the upward axis, and −d for the minimum axial component. The root barycenter identity gives d≥1/3. The depth-four chain gives d≤cos(π/5)⁵<7/20. The five inclination differences, including the closing angle from p₄ to the downward vertical, sum to π. Each is positive because a nonpositive difference would leave the other four with cosine product at most 1/4. The one-angle Jensen bound restricts each difference to [15°,55°], with the endpoint inequalities checked by the replay.

For an extra orbit of length n and inclination α, a centered disk of radius

    (1/n+t cos α)/sin α

lies in its horizontal strip at z=−t whenever this expression is nonnegative. For an orbit of depth k≤3 the angle product gives n≤cos³(α/3). Indeed, one may pad a shorter chain to three steps of angular difference zero, then apply Jensen's inequality to the three cosines. The minimum condition also gives 1/n≥−(20/7)cos α. The minimum disk radius satisfying these bounds over all α is computed using quarter-degree bins. This single bound permits arbitrarily many extra orbits of depth at most three, with any parent or azimuth.

If an extra orbit q is a direct child of pᵢ, choose its half-turn representative so that |q|²≤q·pᵢ. The diameter ball centered at pᵢ/2 gives a sufficient condition for its strip to contain a disk of radius r at z=−t:

    (sin θᵢ)r + sqrt(r²+t²) ≤ B,   B=2/nᵢ+t cos θᵢ.

For B>t the exact positive root of the equality is

    (B²−t²)/(B sin θᵢ+sqrt(B²−t² cos²θᵢ)).

Replacing the denominator by B(1+sin θᵢ) gives a simpler certified lower bound for the allowed radius. At i=4 the child also has axial component ≥(p₄)z. The additional capped-ball lower bounds are the ones derived in the [five-orbit branch proof](../fork/README.md).

For a two-step descendant of pᵢ the two blocker inequalities and the triangle inequality for inclinations give

    n ≤ nᵢ cos²((α−θᵢ)/2).

It also satisfies n≤cos^(i+2)(α/(i+2)) by its depth, together with the same axial lower bound. Taking the strongest lower bound for 1/n at each candidate α gives the grandchild disk. The cache rounds the parent inclination interval out to enclosing multiples of 2° and its reciprocal length downward in increments of 1/50. This relaxation lets many branch nodes share a rigorous disk calculation.

## Area and finite cover

The axial-moment comparison uses the [central chord and two-strip area estimates](../AREA.md). In the lower section the disk must obey all path and extra strips simultaneously. Its radius is the minimum of their individual certified disk radii. In the upper section the first path strip gives an upper width bound. Both area estimates divide by the same central intercept at height zero. The optional two-strip comparison further encloses the zero-height area divided by twice this intercept in sixteen closed bins. All nonpath axial components are ≥−d by hypothesis; the checker therefore uses an upper bound for d for the second-fastest strip expansion. The exact lower and upper axial moments use slabs of width 1/40. There is no material above z=1; omitting any material below −3 can only weaken the contradiction.

The four covers simultaneously allow all depth-at-most-three rows and the extra placements below. Together they cover every candidate choice of the minimizing depth-four vertex in the table. The topology verifier checks this inclusion separately for each vertex.

| Direct children allowed | Two-step descendants allowed | Branch nodes | Strict moment leaves | Product leaves |
|---|---|---:|---:|---:|
| p₃ and p₄ | none | 98,753 | 45,762 | 3,615 |
| none | p₂ | 136,401 | 63,786 | 4,415 |
| p₃ | p₃ | 470,055 | 196,594 | 38,434 |
| p₄ | p₄ | 50,895 | 23,530 | 1,918 |

The product leaves contradict d≥1/3. At every moment leaf the absolute negative axial moment strictly exceeds the positive moment. The [standalone output](DEPTH-FOUR-REPLAY.txt) records the full cover.
