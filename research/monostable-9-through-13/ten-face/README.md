# Ten-face subsets of Reshetov’s witness

All 1,001 subsets of ten of the fourteen support planes in Reshetov’s published coordinates were checked. Thirteen give unbounded intersections. Every one of the other 988 defines a solid with ten facets, and every positive diagonal linear image has **at least two distinct facets whose perpendicular centroid projection lies in its relative interior**. The stable-face count can equal two in this family. These conclusions concern this family only.

Run these commands from this directory.

```sh
python -B diagonal.py
python -B slice.py
```

Both scripts use only the standard library. The second independently sweeps the one-dimensional metrics that stretch one coordinate axis at a time.

## Geometric calculation

A support plane has equation n·x = n·n. All triple intersections and violations are computed once using rational arithmetic. The normals in any ten-element subset span three dimensions (the checker tests this by determinants). Thus a nontrivial recession cone contains a ray cut out by a pair of planes. Testing both cross-product signs for all pairs detects unbounded subsets. Allowing pairs outside the subset is harmless since a direction is accepted only when it satisfies every selected halfspace.

All 344 distinct plane intersections involve exactly three of the fourteen planes. Each surviving vertex of a bounded subset is obtained by retaining its three incident planes and discarding every plane that cuts it off. The checker tests that every selected facet has at least three vertices. Adjacent vertices share two incident planes. Triangulating each facet from a fixed vertex and coning to the interior origin gives the exact volume centroid as a volume-weighted average of the tetrahedron centroids.

Let h_i denote the support offset after subtracting the centroid, so a_i = n_i/h_i is the centered polar vertex. A positive diagonal affine transformation induces a metric with entries d_1,d_2,d_3>0 on the polar vectors. The projection onto facet i lies strictly inside the facet iff every other j satisfies a_iᵀ diag(d)(a_j−a_i)<0. If fewer than two facets are stable, all but at most one i admit some j≠i with the reverse weak inequality. For each i,j these comparisons are linear in d; after positive scaling their integer coefficient vector is n_ik(n_jk h_i−n_ik h_j) in component k.

The replay normalizes d to the simplex and intersects it with each halfspace using homogeneous integer coordinates for polygon vertices. The recursion chooses a face and tries each possible blocker or, at most once, exempts that face. It keeps points and line segments as well as polygons, so a tie on an edge is counted conservatively as a possible blocker. A clipped set with no point in the open simplex is discarded; the coordinatewise sum of its vertices tests this exactly. A face with one inequality holding throughout a polygon can be dropped on that branch. The exhaustive run found no feasible assignment.

## Exploratory construction search

To replay the separate floating-point perturbation search, install NumPy and SciPy and run the following in this directory.

```sh
c++ -O3 -shared -fPIC geometry.cpp -o geometry.so
OPENBLAS_NUM_THREADS=1 python seeds.py
OPENBLAS_NUM_THREADS=1 python search.py
```

This search selects twenty high-scoring deletion/metric seeds, then varies all polar normals and the metric while recomputing the homogeneous centroid. Its scores carry no exclusion weight.
