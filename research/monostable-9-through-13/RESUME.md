# Search for the minimum number of faces

The verified interval is **9 to 14**. The eight-face result is in [upstream PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). It targets upstream main and contains exactly the three evidence files. A maintainer reviews, merges and records accepted results under the [physics verification rules](https://lefttosolve.com/physics/verify). The directories here hold research toward a tighter interval.

Run these commands from this directory with ordinary Python 3 and assertions enabled.

| Faces | Exact replay | What the computation covers |
|---|---|---|
| 9 | `python -B nine-grams/verify.py` | Enumerates 286 canonical rooted blocker trees and excludes 262 using integer positive definiteness. All 24 remaining shapes have full-dimensional rational realizations meeting the blocker and asymmetry constraints about a designated origin. The exact volume centroid gives at least four stable faces on each of these particular realizations. Run `python -B nine-grams/verify_full.py` to check them. Additional planar witnesses are in witnesses.json. |
| 10 | `python -B ten-face/diagonal.py` | Tests all 1,001 ways to retain ten of Reshetov's support planes. Thirteen are unbounded and the remaining 988 fail under every positive diagonal stretch. Independently, `python -B ten-face/padding/replay.py` excludes 560 of 719 rooted ten-label trees. |
| 11 | `python -I -B eleven-face/run.py` | Replays local path obstructions and verifies the identifiers of 1,203 excluded shapes among 1,842 rooted trees. |
| 12 | `python -B twelve-face/fast.py` | Examines the 91 ways to delete two support planes from the 14-face example. Under every positive diagonal stretch, all 91 have at least two strictly stable faces. Each family attains two. |
| 13 | `python -B thirteen-construction/exact.py` | Exact centroid and projection tests on all fourteen single-plane deletions. Three have two stable faces. Includes an additional exactly bistable control from the free-normal search. |
| Rotation symmetry | `python -I rotational-rings/certify.py` | For every proper rotation of order m ≥ 2, at least five nonaxial face orbits are required, so F ≥ 5m+1. The order-two case uses `python -B rotational-rings/strips_driver.py` and a C++17 compiler. The analytic reduction, interval enclosures and moment argument are in the adjacent README. |
| General affine images | `python -B monostable-affine/all_deletions.py` | All 14 single-plane deletions from Reshetov’s example are excluded under every invertible affine map. The standard-library replay verifies 182 possible stable roots. Search uses SciPy. |

A blocker tree records a choice of the face whose plane projection inequality proves a given face unstable. Covering a collection of trees or a family of affinely related polyhedra leaves other realisations possible. Only complete coverage at the current lower endpoint or an explicit smaller example can narrow the interval.

The next nine-face targets are the tree indices printed by `python -B coverage.py`. The Gram classifier alone excludes 262. Exact facet-moment tests use the homogeneous centroid to exclude additional trees. The 13-face construction work can change plane normals and offsets independently. The settled 14-face example and eight-face proof can be replayed from [the preceding checkpoint](../monostable-eight/RESUME.md).

## Further nine-face tests

Run `python -B coverage.py` to replay the combined classification and print the remaining canonical tree indices. At this checkpoint 285 of 286 nine-face trees are excluded. The 23 exclusions beyond the Gram calculation are 145, 193, 198, 199, 204, 205, 206, 207, 252, 253, 254, 255, 256, 257, 258, 261, 279, 280, 281, 282, 283, 284, and 285. The only remaining index is 278, with eight of its nine minimum-support cases already excluded. Coverage counts represent a union of canonical shapes, so a tree verified by more than one method is counted once. The path proof verifies every root support minimizer, including branch 6 using mixed second moments of four slacks. [Path proof](nine-path-complete/README.md) · [Other moment certificates](nine-moments/README.md)

Run `python -B nine-constructions/replay.py` for the exact rational controls found by optimizing 7,234 initial lifts toward a physical construction. The best retained controls have two stable faces.

The full two-plane-deletion affine sweep is now complete. `python -S -B twelve-affine/pairs.py --replay` checks all 1,092 choices of deletion pair and proposed unique stable face. This excludes every invertible affine image of all 91 of Reshetov’s twelve-plane deletions. Continuous contractions of each of the 36 polar edges were also excluded throughout the entire contraction segment under arbitrary positive diagonal scaling in the published axes. A separate neighborhood of the Euclidean metric allows shear. Replay with `python -I -B thirteen-contractions/run.py`.

The interval submitted in PR 224970 is still [9,14]. The remaining nine-face trees prevent increasing the lower endpoint, and the upper construction searches have yet to produce a smaller verified example.

The unique height-four shape with two four-edge arms is excluded by orbital angle bounds, proven exposed rays, verified primal adjacencies, and an integer facet certificate. [Angular derivation](nine-two-arm/PHASE.md) · [Independent check](nine-two-arm/independent-audit/run.py). The terminal-fork (284) uses the homogeneous facet moment inequalities for six consecutive unique blockers. [Proof](nine-fork/README.md).

The exact matrix identity S²+S=4H1ᵀ offers a further test on proposed moment points. The all-diagonal nine-face path example violates all 81 entries before accounting for genuine scalar products. [Formula and reproduction](nine-facet-matrix/README.md). [Monotonicity under adding a face](truncation.md) explains why excluding the unrestricted thirteen-face case would settle the full minimum.

All 24 explicit nine-face Gram realizations also fail under every invertible affine transformation when stability is tested at their true volume centroids. Run `python -B monostable-affine/seed_families.py` to replay all 216 alternatives for the unique stable facet. Other geometric realizations of the surviving tree shapes remain possible.

The cap on one barycentric coefficient is 2/5. It follows from a sharp covariance bound for pairs of nonnegative affine functions. The cap yields a short proof of the two-arm case and excludes tree 205 by tilting the projection nine degrees. [Proof of the cap](nine-weighted/covariance.md) · [Tilted projection](nine-weighted/shape205.md). Across 9 to 13 faces, enumeration of the bounded solids obtained by retaining original Reshetov planes finds at least two stable faces in all 3,378 instances. Run `python -B thirteen-construction/exact_subsets.py` to reproduce the five distributions.

The angular and local path certificates apply to larger trees as well. Run `python -B face_tree_sweep.py` to verify the counts below. These count excluded canonical shortest blocker trees at each face count.

| Faces | Trees excluded | Total trees |
|---|---:|---:|
| 10 | 580 | 719 |
| 11 | 1,261 | 1,842 |
| 12 | 2,647 | 4,766 |
| 13 | 5,377 | 12,486 |

Of the twelve-face shapes, 2,639 are excluded directly and eight more by adding a duplicate label before testing the resulting thirteen-label tree. [Weak padding](ten-face/padding/README.md) preserves the path and support inequalities. For the angular proofs, a copy of a normal can be assigned zero weight in each original convex representation, and a new column can copy the original column with the new row zero. The shortened and tilted projections continue to obey the 2/5 weight cap. None of these arguments require strict inequalities after padding.

Tree 254 is excluded for every minimum-support alternative. For support 7, the checker partitions capped barycentric weights into 168 alternatives, replays 165 integer Gram certificates, and checks three exact lifted facet-moment certificates. [Tree 254 proof](tree-254/CAPPED-254.md).

The last open alternative for tree 278 is root minimum 7. Reproduce 0–5 and 8 with `python -I -B tree-278-seven/replay.py`. Run `python -I -B tree-278-six/replay.py` for the separate unconditional exclusion of 6 from 56,566 exact terms. [Root 6 geometry and proof](tree-278-six/README.md). There is also a short additional replay covering every actual 4–8 face count without relying on a truncation argument. [Small-face verification](small-face/README.md).

The ten-face sweep now also checks unconditioned capped centroid certificates and matches their actual parent arrays to the canonical list. The first ten certificates raise the union from 580 to 590 of 719. Run `python -I -B face_tree_sweep.py` from this directory. A separate upper-bound search optimizes the positive-definite affine metric between support-plane updates. The saved best control from the first 28 trials was exactly checked as having three stable faces by `python -I -B thirteen-inner-metric/replay.py`.
