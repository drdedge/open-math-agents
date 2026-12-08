# Parallel horizontal facet normals on the six-link path

The six side-facet pairs are labelled 1 through 6 along the path, with the stable axial face at the root and the sixth pair lowest. If their horizontal normals have exactly three distinct unoriented directions, the certificate excludes **46 of the 90** ways to assign parallel classes. With exactly four directions it excludes **4 of 65** assignments. In particular, the horizontal normals of orbits 4, 5 and 6 cannot all be parallel, whatever the directions of the first three. The same holds for orbits 2, 5 and 6. These statements cover the entire necessary axial range 0.349 ≤ d ≤ 0.481. [Axial reduction](../six-chain/README.md)

## Comparison for any number of strip directions

Group the strips so that the members of each group share one unoriented normal direction. Distinct groups may also be parallel. The intersection within group G is the centered strip of halfwidth W_G(z), the smallest of the halfwidths of its members at height z. Suppose the negative and positive heights y and t are fixed. For each group let l_G be a lower bound on W_G(y)/W_G(t). Let a and b be the smallest and second smallest of these bounds. Then the section areas satisfy A(y) ≥ ab A(t).

The inequality is automatic when a=0. Otherwise, dilate the section at t by b in both horizontal coordinates. Its area becomes b²A(t). In the group attaining a, reduce the halfwidth of this dilated strip by the factor a/b. This operation leaves at least the fraction a/b of the area. Indeed, the parallel chord lengths of a centrally symmetric convex region form an even function that decreases with distance from the center, so the average chord length in the retained interval is at least the original average. Every resulting group halfwidth is at most its halfwidth at y. This proves the claim without using the angles between the groups.

## Exact check

Run `python -IB replay.py` or pass a worker count after the script name. The verifier uses the two-height width bounds and moment integration of the [two-direction checker](../two-directions/README.md). At each pair of height slabs the C++ program takes the two smallest independently valid group ratios, rounds the product down, and computes a lower bound for the negative-to-positive axial moment ratio. A strict ratio above one contradicts a zero volume centroid.

The 30 entries in `covers.json` specify the required parallel classes and the maximum subdivision depth. A group is a bitmask whose least significant bit represents orbit 1. The checker recomputes every leaf. If several groups in a certified entry also happen to be mutually parallel, the area comparison still holds. Thus each certified entry excludes every coarser partition as well. The Python driver enumerates every partition and counts each excluded assignment once. [Replay output](REPLAY.txt)
