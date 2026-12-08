# Thirteen faces with half-turn symmetry

Of the 48 quotient blocker trees on six paired face orbits and one axial face, **only the single chain remains**. It has full tree index 7719 and parent array (0,1,2,3,4,5). Its sixth orbit must have strictly the most negative axial polar component. Normalize the stable root to z=1 and write this component as −d. The exact calculations require **0.349<d<0.481**. Existence in that range remains open.

The bottom edge can meet only orbits four and five at its endpoints. At least three distinct unoriented horizontal normals and an open interval of sections with at least six sides are necessary. The horizontal normals of orbits 4, 5 and 6 cannot all be parallel. Nor can those of orbits 2, 5 and 6. [Direction partitions](direction-partitions/README.md) [Bottom-edge condition](bottom-edge/README.md) · [Two-direction exclusion](two-directions/README.md)

| Reduction | Exact reason |
|---|---|
| 48 possible trees to 11 | The capped centroid representation requires either two depth-four orbits or a path of length at least five. [Centroid cap](../README.md) |
| 11 to 6 | Horizontal first moments exclude a lowest axial component at depth four in all eleven trees. This eliminates all five trees of maximum depth four. [Enumeration and proof](DEPTH-FOUR.md) |
| 6 to 3 | Trees 1122, 7642 and 7699 have a five-orbit path plus an extra orbit of depth at most three. Including the extra negative-height strip still gives an impossible centroid. [Shallow orbits](../upper-band/README.md) |
| 3 to 2 | Tree 7714 has a depth-four off-path child of the third normal on the five-orbit path. Bounds on its length and inclination exclude the remaining axial minimum at depth five. [Unequal arms](unequal-fork/README.md) |
| 2 to 1 | Tree 7717 has two depth-five children of the same fourth normal. The common blocker and the moment calculation exclude the full range of the lowest component. [Two-tip fork](fork-five/README.md) |
| One possible position on the chain | A minimum at depth five is impossible even with the extra sixth strip, including ties. The two-section test gives the depth-six lower endpoint, and the all-orientation strip comparison gives the upper endpoint. [Transverse slope cover](phase-band/README.md) [Chain proof](six-chain/README.md) · [Upper endpoint](endpoint/README.md) |

The [independent dynamic program](lower/README.md) also supplies lower bounds on d across all six-orbit trees. Each linked proof includes its exact replay.
