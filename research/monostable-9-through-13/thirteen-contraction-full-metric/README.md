# Unrestricted affine metrics along Reshetov contraction (1,3)

The parameter uses the published polar coordinates. The moving plane has polar vector (1−t)a₁+t a₃, with aᵢ=nᵢ/‖nᵢ‖². Recompute the uniform volume centroid for every t. For the complete segment 0 ≤ t ≤ 1, every invertible affine image has at least two strictly stable facets. The 32 closed subintervals of width 1/32 cover 416 interval/root cases. The certificates contain 139,631 interval-specific circuit supports, counting each support once within each subinterval. Boundary-foot degeneracies are included.

Run `python -IBS replay.py --workers 2` to verify every interval certificate and require exact coverage of [0,1]. Each adjacent pair of endpoints is checked for equality. Run `python -IBS cover.py` to inspect coverage during a partial rebuild. Run `python -IBS branches.py 1 3 511 513 1024` for the independent interior seed. Run `python -IBS endpoint.py` for the endpoint interval [32767/32768,1]. These commands use the Python standard library. Partial root sets are continuation checkpoints and do not certify an interval.

## Interval proof

The two endpoint halfspaces enclose the whole moving solid between the intersection and the union of its endpoint solids. The rational volume and centroid enclosure from the sibling contraction checker bounds each centroid coordinate. For an uncentered polar point a and centroid c, the corresponding centered polar point is a/(1−a·c). Interval arithmetic encloses every such point. A fixed invertible diagonal change of coordinates improves conditioning and preserves the family of all positive definite metrics. Supporting-triangle determinants for the raw polar points are affine in t because at most one point moves. Any strictly supported triangle at both ends with matching orientation remains supported throughout. Once 33 distinct edges have been found, Euler’s bound excludes other edges. The fallback includes all other faces as possible blockers.

Write Q for the positive definite metric, normalized to have trace one. Every independent entry has magnitude at most one. For normalized polar normals pᵢ and pⱼ, a face-foot outside the relative interior violates or saturates an adjacent supporting inequality. The corresponding blocker satisfies pᵢᵀQ(pⱼ−pᵢ) ≥ 0. Positive definiteness and distinctness then give pⱼᵀQpⱼ > pᵢᵀQpᵢ. Every interval branch encloses these two coefficient rows and replaces each by a rounded rational midpoint row. Adding a rigorous upper bound on the row error times trace(Q) gives a necessary relaxed inequality. The checker enforces strict rounding headroom so even a zero original blocker produces a strictly positive relaxed row.

For each designated root, the tree branches over possible blockers for other faces. A directed cycle contradicts strict norm increase. At other leaves the checker verifies an exact positive dependency among relaxed blocker rows, norm-order rows, and positive definiteness tests dᵀQd. Thus no root can be the only strictly stable face. If there were zero such faces, the same root test applies.

## Endpoint replay

The endpoint proof reuses all 1,897 patched deletion-1 circuits with 12,966 different six-by-six minors. Each rounded center matrix A has interval uncertainty E and an integer approximate inverse B. The exact integer inequality (|AB−I²Id|+E|B|)v < I²v for a positive vector v certifies nonsingularity of every matrix in the box. Here I is the grid denominator. The determinant sign at A therefore holds throughout. Alternating signs of the seven minors give a positive dependency of rank six. Even if every blocker were tied, rank six would force Q=0. Floating point only proposes B. All proof decisions use exact arithmetic.

## Resuming generation

Generation additionally needs NumPy and SciPy. From this directory run the following commands. Each continuation reuses existing root checkpoints. The generator starts with step 1/32 and bisects the step if the relaxation remains feasible. A feasible relaxed system alone does not produce a physical witness.

```sh
export OPENBLAS_NUM_THREADS=1
python branches.py 1 3 511 513 1024 --build
python cover.py 1 --build --end 7/8
python cover.py -1 --build --end 3/16
python endpoint_seed.py 0 3/16
python endpoint_seed.py 1 7/8
python -IBS replay.py --workers 2
```
