# Search for the minimum number of faces

The local verified interval is **10 to 14**. The stronger nine-face exclusion was pushed to the existing [upstream PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970) head branch at [66d7511](https://github.com/drdedge/open-math-agents/commit/66d75113adace9d138232ca8e1d48d6ccefdc390). The physics evidence consists solely of `run.py`, `README.md` and `claim.json`. The isolated replay completed in 393.1 seconds with one CPU and a 2 GiB limit; the trusted comparator accepted [10,14]. [Replay](submission/independent-replay.log) The upstream submission uses exactly three files under the author’s physics evidence directory. A maintainer reviews and merges the contribution under the [physics verification rules](https://lefttosolve.com/physics/verify).

On 8 December, both the upstream PR and the fork branch reported f9402a2277. The merge incorporated upstream main 757daec475 and contains the verified physics evidence commit 66d75113ad. The upstream PR files API independently returned exactly the three expected blobs. Its description still says 9–14 because GitHub denied the integration permission to edit it. The actual claim and verifier on the PR give **10–14**. [Upstream synchronization receipt](submission/upstream-synchronized.json) · [Current replacement description](submission/pr-body.md)

The combined research checkpoint excludes **670/719** ten-face blocker trees, **1,513/1,842** eleven-face trees, **3,143/4,766** twelve-face trees, and **5,734/12,486** thirteen-face trees. Run `python -I -B face_tree_sweep.py --save-ten` to regenerate the [49 remaining ten-face parent arrays](remaining-ten.json). All 49 pass the model that uses a capped centroid representation for every source. The archived classification includes 42 explicit planar witnesses and seven additional positive-definite block witnesses. The latter establish feasibility in the lifted relaxation. [Ten-face classification](ten-all-source/HIERARCHY.md) · [Combined exact replay](CROSS-FACE-REPLAY.txt)

Three of the seven lifted ten-face cases (545, 546 and 547) also have explicit full-dimensional rational normals with all ten facets exposed and all ten capped source equations feasible. Cases 546 and 547 admit source weights below one third. All seven remain feasible after choosing a minimum-support root and imposing the recorded Gram-coordinate intervals. [Exact rank-three replay](ten-gram-supports/SPACE-REPLAY.txt) · [Conditioned primal certificates](ten-conditioned/README.md)

The minimum over all nondegenerate affine images is exactly two stable faces throughout an explicit full-dimensional neighborhood of each of twelve ten-face controls. Each neighborhood allows independent motion of all thirty polar coordinates and recomputes the uniform volume centroid. A separate covariance inequality distinguishes physically possible cone masses from some exact stationary solutions of the capped source equations. [Neighborhoods and rational radii](ten-affine-neighborhoods/README.md) · [Covariance proof and separator](ten-common-covariance/README.md)

At twelve faces, 182 exact common-mass witnesses include every remaining tree of height nine through eleven. A stronger facet-section test rejects the specific projections in 63 of those 64 tall cases. The height-eleven path still has a rational solution to that test. [Twelve-face witnesses](twelve-higher/README.md)

For the upper endpoint, exact volume-centroid integration ruled out monostability for every invertible affine image of nine ten-face controls and every independent pair of support-plane translations from the three bistable thirteen-face Reshetov deletions. The latter calculation covers all 234 plane pairs, 5,212 chambers and 10,415 parameter triangles. A different rational thirteen-face control from seed 341 still has two stable facets. [Affine proof](ten-affine-controls/README.md) · [Two-plane proof](thirteen-two-offset/README.md) · [Thirteen-face control](thirteen-polar-seeds/bistable.json)

Run these commands from this directory with ordinary Python 3 and assertions enabled.

| Faces | Exact replay | What the computation covers |
|---|---|---|
| 9 | `python -I -B coverage.py` | Exact exclusion of every one of the 286 canonical rooted blocker trees. The blocker tree analysis covers every hypothetical nine-face monostable polyhedron. |
| 10 | `python -B ten-face/diagonal.py` | Tests all 1,001 ways to retain ten of Reshetov's support planes. Thirteen are unbounded and the remaining 988 fail under every positive diagonal stretch. Independently, `python -B ten-face/padding/replay.py` excludes 560 of 719 rooted ten-label trees. |
| 11 | `python -I -B eleven-face/run.py` | Replays local path obstructions and verifies the identifiers of 1,203 excluded shapes among 1,842 rooted trees. |
| 12 | `python -B twelve-face/fast.py` | Examines the 91 ways to delete two support planes from the 14-face example. Under every positive diagonal stretch, all 91 have at least two strictly stable faces. Each family attains two. |
| 13 | `python -B thirteen-construction/exact.py` | Exact centroid and projection tests on all fourteen single-plane deletions. Three have two stable faces. Includes an additional exactly bistable control from the free-normal search. |
| Rotation symmetry | `python -I rotational-rings/certify.py` | For every proper rotation of order m ≥ 2, at least five nonaxial face orbits are required, so F ≥ 5m+1. The order-two case uses `python -B rotational-rings/strips_driver.py` and a C++17 compiler. The analytic reduction, interval enclosures and moment argument are in the adjacent README. |
| General affine images | `python -B monostable-affine/all_deletions.py` | All 14 single-plane deletions from Reshetov’s example are excluded under every invertible affine map. The standard-library replay verifies 182 possible stable roots. Search uses SciPy. |

A blocker tree records a choice of the face whose plane projection inequality proves a given face unstable. Covering a collection of trees or a family of affinely related polyhedra leaves other realisations possible. Only complete coverage at the current lower endpoint or an explicit smaller example can narrow the interval.

The open face counts below the known witness are 10, 11, 12 and 13. The 13-face construction work varies plane normals and offsets as well as the affine metric. The exact 14-face example and eight-face proof can be replayed from [the preceding checkpoint](../monostable-eight/RESUME.md).

## Further nine-face tests

Run `python -I -B coverage.py` to replay the complete nine-face classification. The Gram classifier covers 262 cases. The remaining 24 are covered by additional angular and facet-moment tests. The final tree has parent array (0,0,1,3,4,5,6,7). Run `tree-278-seven/replay.py` for minimum supports 0–5 and 8, `tree-278-six/replay.py` for 6, and `tree-278-final/verify.py` for 7. The final support uses 35,459 exact certificate terms and five signed-square facet-moment blocks. The combined replay matches the actual rooted shapes against an independently generated exhaustive enumeration.

Run `python -B nine-constructions/replay.py` for the exact rational controls found by optimizing 7,234 initial lifts toward a physical construction. The best retained controls have two stable faces.

The full two-plane-deletion affine sweep is now complete. `python -S -B twelve-affine/pairs.py --replay` checks all 1,092 choices of deletion pair and proposed unique stable face. This excludes every invertible affine image of all 91 of Reshetov’s twelve-plane deletions. Continuous contractions of each of the 36 polar edges were also excluded throughout the entire contraction segment under arbitrary positive diagonal scaling in the published axes. A separate neighborhood of the Euclidean metric allows shear. Replay with `python -I -B thirteen-contractions/run.py`.

The nine-face exclusion together with [vertex truncation](truncation.md) rules out all smaller face counts. Reshetov’s rational 14-face witness gives the upper endpoint. The exact minimum within this interval remains open.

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

The joint sweep now also replays exact capped-centroid certificates from eleven and twelve faces. The first combined snapshot covers **620/719** ten-face shapes, **1,312/1,842** eleven-face shapes, **2,677/4,766** twelve-face shapes and **5,377/12,486** thirteen-face shapes. Each record supplies its actual parent array, checked against a canonical tree of that size. The aggregate solver counts below the upper bound are partial. [Joint replay](CROSS-FACE-REPLAY.txt)

The next checkpoint adds the first unconditional 13-face root-column certificate, with 25 exactly positive-definite 13×13 blocks. The combined replay reaches **622/719**, **1,353/1,842**, **2,702/4,766**, and **5,378/12,486** for 10–13 faces respectively. The exact trial replay checks all 112 rationalized shapes from the metric search, including alternate blockers at the true volume centroid. Three have two stable faces. The verified upper endpoint remains fourteen.

A capped root-centroid column also permits [root-leaf compression and deletion](root_leaf_reduction.md). The retained coefficients are checked against the same cap after the vector reduction. The current combined sweep covers **622/719**, **1,397/1,842**, **2,740/4,766** and **5,470/12,486** at 10, 11, 12 and 13 faces. The unsheared floor-and-roof family has at least two strictly stable faces by the [isolated-normal argument](thirteen-roofs/README.md).

GitHub confirmed all three evidence blob hashes on the source branch after the fast-forward push. At the 23:46 UTC check on 7 December 2026, GitHub still reported the former upstream PR head 3d54e48623. The source branch reported 66d75113ad. The integration was denied permission to edit the upstream PR body and its browser page returned HTTP 500. The prepared replacement text is in `submission/pr-body.md`. The existing PR remains the one to monitor. Recheck its live head before describing the update as synchronized or merged.

The updated larger-face replay includes four ten-face exclusions conditioned on all root supports of their trees. These are the trees with indices 213, 252, 262 and 269 in the ten-face canonical list, as checked by their parent arrays. The latest combined checkpoint covers **626/719** ten-face shapes, at least **1,397/1,842** eleven-face shapes, **2,908/4,766** twelve-face shapes and **5,602/12,486** thirteen-face shapes. These partial results do not narrow the certified interval on the submitted branch.

The current checkpoint adds an exact one-column classification for the twelve-face shortlist. All 2,119 shapes beyond the previous baseline are classified. Of these, 407 have integer dual exclusions and 1,712 satisfy the relaxed model. Run `python -BS classification.py` in [twelve-centroid](twelve-centroid/classification.py). The combined sweep also replays 29 complete ten-face support cases, checks edge-only nine-face seeds, compresses sibling normals inside their common parent ball and tests extreme root supports on subtrees. [Reduction lemmas](root_leaf_reduction.md) · [Combined transcript](CROSS-FACE-REPLAY.txt)

The remaining cases need constraints beyond weak centroid representations. Exact ten-face examples with exposed three-dimensional normals meet all those representations at a designated interior point. Shared facet masses and planar sections give rational exclusions on entire neighborhoods of 28 sampled configurations, using only bounds on two rows of the Gram matrix. These are local exclusions within the named tree shapes. [Strict normal witnesses](ten-gram-supports/strict-witnesses.md) · [Section method and intervals](ten-physical-mass/strict/README.md)

Every single-plane translation of the three bistable thirteen-face direct deletions of Reshetov's polyhedron has now been tested exactly. For positive offsets the 78 direct and reciprocal charts cover 441 chambers. Nonpositive offsets remove at least one fixed facet in each of the 39 families. [Proof and standalone replay](thirteen-transition/README.md)

The twelve-face addendum independently replays 20 additional, distinct two-source exclusions within the 1,712 survivors of the one-source classification. Run `python -I -B twelve-two-centroid/replay.py`. They raise twelve-face coverage to **3,074/4,766**. The edge-only one-root model is also completely classified at sizes two through nine. At nine labels, 253 shapes are impossible and each of the remaining 33 has a rational witness for that model. The full nine-face exclusion uses the additional physical constraints described above. [Twelve-face addendum](twelve-two-centroid/REPLAY.txt) · [Small-model classification](edge-only-nine/CLASSIFICATION.txt)
