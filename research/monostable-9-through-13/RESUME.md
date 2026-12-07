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

The 9-face work should prioritize trees outside the exact replay and facet moment constraints that use the homogeneous centroid. The 13-face construction work can change plane normals and offsets independently. The settled 14-face example and eight-face proof can be replayed from [the preceding checkpoint](../monostable-eight/RESUME.md).

## Further nine-face tests

The simple path on nine labels has root-support branches indexed by a facet attaining the smallest dot product with the root normal. The test `python -B nine-ray-path/dual_check.py nine-ray-path/dual-f012-8.json.gz` excludes the terminal-facet branch with three diagonal slacks. Independent rational examples in the two-slack relaxation demonstrate where that earlier method loses information. See [the path proof notes](nine-ray-path/README.md) for assumptions and replay commands.

The path replay also excludes support branches 0–4 and 7; for branch 7 use `python -B nine-ray-path/dual_check.py nine-ray-path/local-dual-f0123-7.json.gz`. Among its nine possible support labels, only 5 and 6 are unresolved in this checkpoint. The height-four angular and cross-sectional constraints can be checked with `python -B rotational-rings/arms_driver.py`. Their geometric hypotheses are given in [the width derivation](rotational-rings/arms.md).
