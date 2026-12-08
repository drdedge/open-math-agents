# Homogeneous oblique prisms

The [centroid proof](THEOREM.md) excludes every geometric prism from the monostable class, at every face count. It applies to the convex hull of a polygon and its translate, including arbitrary invertible affine changes. A solid with the face incidences of a prism need not have this geometry.

Run `python -IB silhouettes.py` to independently test every shear direction, magnitude and cap separation for the projected silhouettes of three solids in 51 rational directions. The source solids are the Reshetov fourteen-face example, the near-deletion monostable control, and its thirteen-face two-stable deletion. The program recomputes the planar area centroid for each projected polygon. Run `python -IB controls.py` for rational examples attaining two with zero, one and two stable caps, and an off-centroid positive control for the feasibility test.

## Eliminating the prism parameters

Write the planar polar vertices about the reference point as p_i. The prism has lateral polar points (p_i,0) and cap points ±(u,v) with v>0. These describe every shear and cap separation. A polar point a has a strict blocker b when a·b>|a|². Successive blockers strictly increase norm. In a nondegenerate monostable solid the sole stable polar point must have the unique largest norm, which precludes a cap root.

Write u=k d with k>0; u=0 gives two stable caps. Put m=min(max_i d·p_i,−min_i d·p_i). Both caps can be strictly blocked iff k²|d|²+v²<k m. Every lateral vertex i lacking a strict lateral blocker, apart from the proposed root, must satisfy k |d·p_i|>|p_i|². Positive k,v satisfying the combined requirements exist iff

    m |d·p_i| > |p_i|² |d|²

for every such i. With k<m/|d|² both cap lengths are below the unique lateral maximum for the chosen v. A tie at the lateral maximum precludes a sole stable root. The code constructs k and v rationally when it finds a strictly feasible direction, then checks the complete blocker comparisons.

## Testing all directions

Use d=(1,t) or (t,1), −1≤t≤1, up to sign and positive scale. Split at each change of support vertex, sign of d·p_i, and choice of the support attaining m. On each interval the requirements are quadratic inequalities in t. Test rational interior samples between their real roots, or discard an interval when an exact quadratic maximum proves a strict inequality impossible. Quadratic irrational roots are identified by primitive irreducible polynomial and root sign and isolated by rational intervals. Strict feasibility is open, so no chart boundary or polynomial root can be an isolated feasible direction.

The larger replay `python -IB silhouettes.py --bound 3` checks 195 directions per source solid, giving 585 projected prism families. The [counts by number of facets](REPLAY-195.txt) include each source and direction once.
