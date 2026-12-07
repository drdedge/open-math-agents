# Search for the minimum number of faces

The verified interval is **9 to 14**. The eight-face result is in [upstream PR 224970](https://github.com/lefttosolve2/open-math-agents/pull/224970). It targets upstream main and contains exactly the three evidence files. A maintainer reviews, merges and records accepted results under the [physics verification rules](https://lefttosolve.com/physics/verify). The directories here hold research toward a tighter interval.

Run these commands from this directory with ordinary Python 3 and assertions enabled.

| Faces | Exact replay | What the computation covers |
|---|---|---|
| 9 | `python -B nine-grams/verify.py` | Enumerates 286 canonical rooted blocker trees and checks a subset using integer positive definiteness. The unresolved shapes are the complement of the trees in nine.json.gz. |
| 10 | `python -B ten-face/diagonal.py` | Tests all 1,001 ways to retain ten of Reshetov's support planes. Thirteen are unbounded and the remaining 988 fail under every positive diagonal stretch. |
| 11 | `python -B eleven-face/verify.py` | Enumerates 1,842 canonical rooted trees and replays local path obstructions. The printed coverage concerns rooted trees. |
| 12 | `python -B twelve-face/fast.py` | Examines the 91 ways to delete two support planes from the 14-face example. Under every positive diagonal stretch, all 91 have at least two strictly stable faces. Each family attains two. |
| 13 | `python -B thirteen-construction/exact.py` | Exact centroid and projection tests on all fourteen single-plane deletions. Three have two stable faces. Includes an additional exactly bistable control from the free-normal search. |
| Rotation symmetry | `python -I rotational-rings/certify.py` | For proper rotations of order m ≥ 3, at least five nonaxial face orbits are required, so F ≥ 5m+1. The analytic reduction, interval enclosures and moment argument are in the adjacent README. |
| General affine images | `python -B monostable-affine/certify.py 0 --verify` and likewise for 10 | Exact coefficient checks or strict blocker cycles exclude individual possible stable faces in two 13-plane deletions under **every** invertible affine map. Replay prints the excluded root identifiers, indexed within the retained list. Search uses SciPy. |

A blocker tree records a choice of the face whose plane projection inequality proves a given face unstable. Covering a collection of trees or a family of affinely related polyhedra leaves other realisations possible. Only complete coverage at the current lower endpoint or an explicit smaller example can narrow the interval.

The 9-face work should prioritize trees outside the exact replay and facet moment constraints that use the homogeneous centroid. The 13-face construction work can change plane normals and offsets independently. The settled 14-face example and eight-face proof can be replayed from [the preceding checkpoint](../monostable-eight/RESUME.md).
