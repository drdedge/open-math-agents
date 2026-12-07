# Two-arm angular and incidence reductions

Use the labels in moment_base.py, with odd and even arms at consecutive depths. Normalize |a₀|=1, take it as the upward axis, and choose terminal 7 to minimize z=a·a₀. Under the homogeneous centroid condition −a₀/3 belongs to the polar hull. Thus D=−z₇≥1/3; depth bounds give D≤cos(36°)^5<.347. Write hᵢ for the horizontal vector of aᵢ and nᵢ for its norm.

## Tilted supports

A depth-d point can have norm at most cos(θ/d)^d at inclination θ. This follows from the blocker inequality along each edge and the concavity of log cos on the signed inclination changes. Given a unit downward normal tilted by angle α in any horizontal direction, its dot product with a depth-d point, divided by cos α, is at most

    C_d^-(α) = sec α cos((180°−α)/(d+1))^(d+1).

When the tilt points opposite the endpoint's horizontal projection, replace the minus sign by a plus to get C_d^+(α). To see the second bound, the dot product is n cos(180°+α−θ); apply the same Jensen argument including this last angle if the dot product is positive. A nonpositive dot product needs no estimate. The unrestricted bound uses the ordinary triangle inequality for angles. Depths smaller than d can be padded to d by duplicate normals. C_d^- increases with α; C_4^+ decreases in the interval used below, by logarithmic differentiation.

Tilt by 10° away from either terminal's horizontal projection. The normalized support at that terminal is at most C_4^+(10°); at each shallow face it is at most C_3^-(10°); at the other terminal it is at most C_4^-(10°). The checker verifies that 73% of the larger of the first two bounds plus 27% of the third is strictly below 1/3. A representation of −λa₀ with λ≥1/3 must therefore assign strictly more than 27% to each terminal. This includes the facet-slack barycentric representation of −a₀/3, giving S_{70},S_{80}>.81 with the moment normalization in basis.py.

In particular the first supporting point −λa₀ on the boundary of the polar (move outward along the downward ray) cannot have a polar support triangle omitting either terminal. Its containing polar face has both terminal vertices. If it is an edge this is the desired edge 7–8. If it is a polygon, the two vertices are consecutive: deleting either terminal excludes the point, so the point lies strictly inside both cut-off ears relative to the opposite diagonal. The interiors of the cut-off ears at nonconsecutive vertices are disjoint (triangulate using their two noncrossing ear diagonals). The same conclusion holds for a triangle directly. Therefore the two terminal primal facets share an edge. A primal lowest vertex is incident to both terminals and at least one shallow face. Triangulating its polar face gives six possible three-vertex supports {7,8,k}, k=1,…,6. The barycentric weights in a support triangle may vanish on the shallow vertex.

The axial component bounds at the deep end of the odd arm force its final supplementary inclination into (22°,49°). For a fixed last increment b the cosine product is at most cos(b) cos((180°−b)/4)^4, and both endpoint tests are strictly below 1/3. The even terminal also has a nonzero horizontal projection: tilt away from the odd terminal by 3.25°. Only the even terminal can reach normalized support 1/3, since the other terminal and shallow faces fall strictly short. Hence
−z₈+.057|h₈|≥1/3. If h₈ vanished, its downward axial extent would be at most cos(180°/4)^4=1/4. This bounds terminal inclinations and norms on both arms.

The angle between their horizontal projections exceeds 155°. Otherwise tilt 15° from downward, away from their bisector. The normalized dot at either terminal equals that for a tilt opposite its horizontal projection at an effective angle arctan(tan(15°) cos(Δ/2))≥3.25°. Thus both terminals fall below 1/3 by the C_4^+ bound, and all shallow faces fall below 1/3 by C_3^-(15°), a contradiction.

The ray −2a₀−a₇ has tilt α with tan α=|h₇|/(2+z₇) ∈ (tan 4°,tan 14°). Only terminal 8 can reach the required normalized support 1/3. Likewise −2a₀+a₇ is tilted toward h₇ by less than 14°. Its support at terminal 7 dominates terminal 8, because z₇≤z₈ and a₇·(a₇−a₈)>0 by the obtuse horizontal separation. All shallow faces fall below 1/3. These rays therefore hit facets 8 and 7 respectively. The earlier extra probe −48a₀+a₇−a₈ hits facet 7 by the depth-three axial support gap and the norm bound 1.

## All eight unique blockers

Run `python phase_check.py` and compare its output to cross-gaps.json. The verifier uses outward fixed-point arithmetic with Q=10^8, exact rational Taylor bounds on quarter-degree cosines, and integer comparisons. For each terminal inclination box Θ it retains only norm intervals satisfying the terminal support lower bound shown above and the depth-four Jensen upper bound. At an earlier inclination θ and depth d, its norm n lies below cos(θ/d)^d and above n₄/cos(|θ−Θ|/(4−d))^(4−d). With φ the relative azimuth between this normal and its terminal, the angular separation δ satisfies

    cos δ = cos θ cos Θ + sin θ sin Θ cos φ,
    n₄ ≤ n cos(δ/(4−d))^(4−d).

Each azimuth box endpoint whose larger azimuths would violate this inequality is a rigorous upper bound on φ. Combining the two per-inclination bounds φ,ψ on different arms, their relative azimuth is at least max(0,155°−φ−ψ). Taking outward upper dot products and signed outward norm factors proves a positive lower gap aᵢ·(aᵢ−aⱼ) for every opposite-arm face at depth at least d(i)−1. The first integer in each output pair is this gap times Q rounded down; the second is an upper bound for Q aᵢ·aⱼ. All 26 ordered gaps exceed 0.024 in units of |a₀|².

Earlier layers cannot strictly block by shortest depth. Later vertices on the same arm have smaller norm. Every nonroot vertex consequently has its parent as unique strict blocker. A linear functional on a polytope that can increase from a vertex increases along an incident edge, by the tangent-cone description. Thus parent and child are consecutive polar vertices and adjacent primal facets. Together with the terminal edge this yields a nine-edge Hamiltonian cycle in the polar graph. The child ray exposes its parent, furnishing eight valid facet-moment probes.

## Moment replay

The diagonal degree-four Bernstein relaxation in bernstein.py enforces scalar and vector divergence for all polynomials in t=s₀/4 up to fourth degree. Its facet/volume coefficients represent H_{k,j}=3w_k E_k B_{j,p}(t) and V_j=E B_{j,p}(t). The identity div(xB) gives the scalar rows and ∇B=−a₀B'/4 gives vector rows. The facet-7 projected divergence with apex at the negative-root ray gives E₇[2B+(t−t_v)B']≥0. It admits an exact relaxed point. So does the signed three-slack mixed model on {0,7,8} with the first three exposed probes. Run `python check.py local-barrier-m0_p4-7.json.gz` and `python check.py local-barrier-m078-7.json.gz` to verify these barriers. Neither is a rank-three physical realization.
