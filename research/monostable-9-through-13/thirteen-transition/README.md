# Continuing 13-face bistable controls

The numerical search starts from seven 13-face controls, including three exact Reshetov deletions and the two sheared roof controls. All 13 supporting planes may move. At each iterate, integration over the actual solid supplies its volume centroid and its analytic derivatives. If the centroid is zero and the polar normal on face i is y_i, define

    g_ij = y_i·(y_j−y_i) / (|y_i| |y_j−y_i|).

For a finite intersection line of the two planes, the signed distance of the foot on i to that line, as a fraction of face i's support distance, equals g_ij/sqrt(1−g_ij²). Thus maximizing g_ij over j selects the actual nearest active halfspace constraint when the foot is inside. All other unstable faces must keep a strictly positive blocker margin, and the designated stable face must keep every margin negative. A fixed support witness exposes each polar vertex during a local continuation step. Subsequent steps recompute witnesses. The transfer search attempts to attach another part of the blocker graph to the retained stable face before moving across the target's boundary. The escape search additionally requires a proposed blocker to be longer than the target by a prescribed fraction.

Two individually small angular margins can be a geometric degeneracy. The exact identity |y_i|g_ij+|y_j|g_ji=−|y_i−y_j| rules out strict mutual blockers. On the stored near-transition instance, the true volume-centroid feet give stable labels 5 and 9. Face 9's nearest rival is 10, whose only strict blocker is 9. Its next rival has g less than −0.699. The standard-library command `python -I verify_near.py` replays the integral and these angular comparisons by rational arithmetic and exact integer square roots. The file reports rigorous bins of width 10⁻⁹.

## Continuous offsets with exact centroids

For the three bistable direct deletions (original Reshetov labels 1, 9, 10, zero-based), choose any one of the thirteen remaining planes and multiply its support constant by t, leaving its orientation and the other twelve planes fixed. The scripts cover the entire real line using these three tests.

* For 0<t≤1, enumerate feasible vertex triples by exact linear inequalities in t.
* For t≥1, scale the whole polyhedron by 1/t. In the resulting parameter u=1/t, the selected plane is fixed and every other support constant varies linearly in u. The interval is again (0,1].
* For t≤0, a fixed facet absent at t=0 remains absent because further cutting only shrinks its intersection with the body. The checker finds such a facet for each of the 39 choices by exact intersection and affine-dimension tests.

On either positive chart, the solution of each nonsingular triple of support planes is affine in the parameter. Its feasibility interval is the intersection of finitely many linear halfspaces in that parameter. Sorting their endpoints gives chambers with fixed vertex incidence. Every extreme vertex of a full-dimensional bounded polyhedron is captured by some independent triple. Repeated triples at nonsimple vertices are merged. Within an open chamber, each face is fanned into triangles, and the tetrahedra formed with the interior origin give six-volume V of degree at most three and degree-at-most-four moment numerator M, with centroid M/(4V). The determinant of each moving tetrahedron has constant orientation in the open chamber. The same polynomial values at its endpoints follow by continuity, including a topology change. At strictly positive parameters the body contains the origin in its interior. The reciprocal chart's formal endpoint 0 is never needed for a stability conclusion.

For plane normals n_i and offsets b_i, the sign of the slack of face j at the perpendicular foot on face i equals the sign of

    |n_i|²(4V b_j−n_j·M) − (n_i·n_j)(4V b_i−n_i·M).

The degree is at most four. Five exact evaluations recover its degree-four Bernstein coefficients. Nonnegative coefficients with at least one positive coefficient prove strict positivity on the whole open interval. If a single chamber requires different pairs of stable facets, exact midpoint subdivision repeats this test. At every positive subdivision or chamber endpoint the polynomial values are checked directly. Every interval needs two faces with all other slacks strictly positive. This argument covers continuous deformations and is independent of numerical optimizer behavior.

Run `python -B offset.py --all-positive` and `python -B negative_offsets.py` from this directory. Both scripts use only the standard library. Each of the 78 positive-chart records must have zero unresolved intervals; the negative-offset check must name a missing fixed face for all 39 families. Original labels in the scripts refer to pre-deletion indices, and the varied face label is assigned after deletion.

All 78 positive-chart checks passed over 441 combinatorial chambers with 4 additional midpoint subdivisions. Every nonpositive-offset check identified a missing fixed facet. Consequently no single-plane translation of any of these three bistable controls can give a 13-face monostable body. The numerical search with freely moving normals also produced no exact monostable witness.
