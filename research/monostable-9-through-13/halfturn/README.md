# Thirteen or fifteen faces with rotational symmetry

The minimum face count for a nondegenerate homogeneous monostable convex polyhedron **with a nonidentity proper rotational symmetry** is either 13 or 15. The two endpoints come from an exclusion of every eleven-face half-turn case and a rational fifteen-face construction. Whether such a thirteen-face polyhedron exists remains open. For the unrestricted problem the verified interval is [10,14].

## Reduction to two trees with eleven faces

Put the uniform volume centroid at the origin and normalize the unique stable face to the plane z=1. A nonidentity proper rotation preserving the polyhedron has finite order m and fixes this face. Every axial facet would be stable, since averaging a relative interior point of that facet over the rotations gives an interior point on the axis. Every other facet has a free orbit of size m. The previous [rotation-orbit argument](../rotational-rings/README.md) requires at least five nonaxial orbits, hence at least 1+5m facets. For a minimum at most fifteen this forces m=2 and an odd number of facets, at least eleven.

Write the support planes as p·x=1 with the stable polar normal p₀ pointing upward and of unit length. For any unstable facet i there is a blocker j satisfying pᵢ·pⱼ ≥ |pᵢ|². The norm strictly increases towards the blocker. Choose blockers equivariantly by rotating the choice on one representative of each nonaxial pair. This produces a tree on the orbits, rooted at the stable facet.

At depth k a negative vertical component has magnitude at most cos(π/(k+1))^(k+1). Along the path, each successive length is bounded by the preceding length times the cosine of the inclination difference. Include the final angle to the downward vertical, and apply concavity of log cos to the k+1 signed angles summing to π. In particular depths up to three permit at most 1/4, and depth four permits less than 7/20.

The polar centroid identity represents −p₀/3 as a convex combination of normals with every individual coefficient at most 2/5. If only one pair reaches depth four and none reaches depth five, the downward projection of this combination is at most (4/5)(7/20)+(1/5)(1/4)=33/100, below 1/3. If no pair reaches depth four, the bound is smaller still. The identity and coefficient cap follow from the [facet-moment derivation](../nine-weighted/covariance.md).

With eleven faces there are exactly five nonroot orbits. They must therefore form either a single chain of length five or a chain whose third orbit has two terminal children. All relative orientations of the paired normals are allowed.

## Excluding both trees

* For the fork, compare the horizontal sections above and below the centroid. The two terminal normals lie in blocker balls determined by their common parent. Their simultaneous strip-width bounds force strictly negative axial first moment. The exact cover visits 2,090,693 nodes. The same verifier excludes the five-orbit chain when a lowest normal occurs at depth four, including ties. The first three depths cannot attain the required downward component of 1/3. [Derivation and replay](fork/README.md)
* The remaining chain has its lowest normal at depth five. Its downward component d lies between 1/3 and 27/64. Comparing two horizontal sections, with a centered strip imposed on the upper section, gives a necessary inequality on the positive and negative first moments. The full-range integer verifier contradicts it on every admissible box. Its 3,061 nodes leave zero unresolved boxes. [Derivation and replay](upper-band/README.md)
* A second calculation partitions the axial range at 7/20 and bounds the angles differently. [Independent derivation](AREA.md) · [Lower range](lower-band/REPLAY.txt) · [Upper range](slice-comparison/REPLAY.txt)

## Explicit solids

The [fifteen-face example](witness/planes.json) has 26 vertices and is invariant under (x,y,z) ↦ (−x,−y,z). Its unique stable facet is the upper axial cap. The verifier reconstructs every facet and integrates the actual uniform volume centroid before testing the projections. Run `python -IB witness/replay.py` from this directory. [Exact output](witness/REPLAY.txt)

A one-facet deletion followed by deformation also gives a [fourteen-face monostable solid](fourteen/README.md) for the unrestricted problem. An exact [double-deletion replay](deletions/README.md) describes the thirteen-face controls from deleting two planes of the fifteen-face witness.
