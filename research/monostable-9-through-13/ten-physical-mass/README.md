# Shared cone masses and central planar sections for ten facets

Run `python -I -B replay.py` for an exact rational replay using only the Python standard library. There are four rational ten-point configurations, on canonical trees 349, 395, 431, and 432. All ten capped opposite-source rows are feasible on the same Gram matrix in each case. Even adjoining one common, centered, capped cone-mass vector λ and all inequalities μ_hk ≤ 4λ_k leaves every point feasible. The rational weights are in shared.json.

For a three-dimensional polyhedron containing its volume centroid at zero, write its facet inequalities as a_k·x ≤ 1. Let λ_k be the volume fraction of the pyramid formed by zero and facet k. It satisfies Σλ=1, Σλ_k a_k=0, and λ_k≤1/4. Write s_h=1−a_h·x and let μ_hk=λ_k E_Fk s_h, with uniform facet expectation. The divergence theorem gives Σ_k μ_hk=1 and Σ_k μ_hk a_k=−a_h/3. Also μ_hh=0. The cap μ_hk≤10/27 follows from the facet derivative bound in ../eleven-two-centroid/facet-cap.md. Both s_h and 4−s_h are nonnegative throughout the body by the centroid asymmetry inequality.

Fix a two-dimensional plane E through zero and project all normals onto E, writing v_k for the resulting planar coordinates. The entire section P∩E is given by v_k·y≤1 for every k, regardless of the other normal coordinates. Intersect every pair of nonparallel boundary lines, keep points satisfying all inequalities, and assign each such point y to *every* facet k attaining equality there. These are explicit points on the original three-dimensional facets.

For any nonnegative affine slack g on a convex planar facet F and y∈F, g(y) ≤ 3 E_F g. Indeed the set {g≥tg(y)} contains ty+(1−t)F for t∈[0,1], so integrating its relative area gives the bound. Applying this to s_h and 4−s_h gives

    λ_k max_y(1−v_h·y) ≤ 3 μ_hk ≤ λ_k (8 + min_y(1−v_h·y)),

with extrema over the computed section points belonging to F_k. All source rows use the same physical λ. Given the planar normal coordinates, these are rational linear inequalities in λ and μ. The exact checker verifies positive linear combinations and enforces a strictly positive contradiction after allowing each variable its full interval [0,1]. It enumerates all pair intersections exactly. The gap printed as a decimal is for reporting only.

These inequalities already exclude the displayed normal projections for 395, 431 and 432 with the root source alone. The all-source version excludes all four configurations. Consequently no centroid-centered three-dimensional polyhedron attains the specified projections even if all orthogonal components of its facet normals can vary freely. Other normal projections for these tree shapes remain open.

The two arms turn with rational tangent t and multiply the complex coordinate by (1+it)/(1+t²) at each step. The exact tangents, parent arrays and truncation to five turns appear in physical.py and parents.json. weak.py checks the blocker-tree inequalities directly and verifies convex weights for each independent source as a convex combination of three capped extreme distributions. The discovery scripts probe.py, singles.py, pair349.py, and the generation modes of physical.py, shared.py and weak.py use numerical solvers only to find the rational certificates.

Tree 349 separates the individual and common mass assumptions. Each of its ten single-source models augmented by *all* section inequalities is exactly feasible when given its own centered cone-mass vector. Enforcing those same inequalities for just sources 0 and 1 with a common cone-mass vector is already impossible. single349.json contains the ten rational feasible points. pair349.json is a 25-term dual with a normalized rational contradiction margin greater than 0.01024.
