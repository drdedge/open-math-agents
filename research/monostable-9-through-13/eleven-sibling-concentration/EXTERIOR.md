# The second trunk ancestor requires a shallow exterior source contribution

Normalize the root normal u to unit length. Consider any shortest blocker tree of depth five with unique vertices at depths three and four. The four-edge path from the root to the depth-four vertex p is the trunk. All deepest vertices are children of p. Let E denote the unit direction of the component of p perpendicular to u. Let g be the depth-two trunk vertex. Write J for the labels outside the trunk and its deepest children. Every label in J has depth one or two.

In a homogeneous monostable realization the physical source row of g satisfies

    Σ_{j∈J} μ_gj > 56/485,
    min_{j∈J} E·a_j < −13/75.

Thus some shallow branch must extend to the opposite side of the trunk in the E direction. The exterior cone-volume fraction is greater than 14/485 because every physical coefficient satisfies μ_gj≤4H_j.

The [trunk inclination proof](../ten-395-azimuth/README.md) gives 77/125<q=tan(θ/4)<821/1000, where θ is the angle between p and u. Its hypotheses use the four trunk edges, the depth-two projection bound on exterior labels, and the blocker ball for deepest children. Both the first and second trunk ancestor estimates carry over with the same constants for the same reason. In particular E·g>13/25, the other nonroot trunk normals have positive E projection, and the root has zero projection. The proof requires no bound on the number of exterior labels or deepest children. [Ancestor estimates and their derivation](../ten-349-root-orders/README.md)

Put n=|p| and s=sin θ. Each deepest child a lies in the open ball of radius n/2 about p/2, so E·a>−n(1−s)/2. The four-edge path gives n≤(1+q²)⁻². The exact interval calculation below shows n(1−s)/2<1/9 throughout the stated range. Hence every nonexterior label has E projection at least −1/9. Each exterior label has projection on −E at most cos(π/6)³=3√3/8<13/20 by the depth-two path bound, padding depth-one paths with a zero angle. The source row for g averages all the E projections to −E·g/3<−13/75. Writing m for its total exterior weight yields

    13/75 < (13/20)m+(1/9)(1−m),

so m>56/485. At least one exterior label must project below the required mean, since all other labels are above it. When there are just two exterior labels, their total weight is at most 20/27. The same comparison shows that some exterior label has projection less than −439/2250 (equivalently −(13/75−7/243)·27/20).

Run `python -IBS exterior.py` to check the inclination intervals, both mass comparisons and the number of trees to which the geometry applies. The census gives 7, 14, 26 and 45 tree shapes on ten through thirteen labels with at least three deepest children. These figures count geometric hypotheses irrespective of earlier exclusions. The source-mass estimate is a necessary condition and alone adds no whole-tree exclusion at eleven or twelve faces to the tree census. The subsequent capped-tilt exclusions are disjoint from these qualifying shapes at eleven and twelve faces.
