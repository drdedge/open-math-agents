# Thirteen faces with half-turn symmetry

A thirteen-face monostable solid with a half-turn would have one axial facet and six paired orbits. Its quotient blocker tree can take 48 shapes. Only the three trees below remain after the exact checks. Label 0 denotes the root, and the kth entry of each array gives the parent of orbit k, starting at k=1.

| Full tree index | Parent array of the six paired orbits | Remaining position of a lowest polar normal |
|---|---|---|
| 7714 | (0,1,2,3,3,5) | Depth five on the longer arm |
| 7717 | (0,1,2,3,4,4) | At least one of the two depth-five tips |
| 7719 | (0,1,2,3,4,5) | Depth five or six on the single chain |

The capped centroid representation requires two depth-four orbits or a height of at least five. That leaves eleven trees. In all eleven, a lowest axial component must occur below depth three. Comparing first moments rules out every placement at depth four, including ties. This eliminates all five trees of maximum depth four. [Centroid and cap argument](../README.md) · [Depth-four proof and enumeration](DEPTH-FOUR.md)

Among the other six trees, 1122, 7642 and 7699 each consist of a path of length five plus one extra orbit of depth at most three. A lowest component at depth five in any of these would violate the section comparison even after accounting for the extra strip. This excludes those three shapes completely. The argument permits arbitrary relative horizontal directions and includes any number of shallow extra orbits. [Proof](../upper-band/README.md) · [Shallow-orbit replay](../upper-band/REPLAY.txt)

For the six-link path, direct integration over the allowed support planes also proves d<48191/100000 for the magnitude d of its most negative axial component. [Endpoint exclusion](endpoint/README.md)

For all three candidates a dynamic program applied to the ancestors' strip widths proves d>417/1250. For the two trees of maximum depth five it gives d>169/500. If the single six-orbit chain attains its minimum at depth five, it gives d>167/500. On the fork with two depth-five tips, an additional comparison excludes two intervals near the ends of the possible depth range. [Lower bounds on d](lower/README.md) · [Two-tip fork](fork-five/README.md)

From this directory run `python -IB depth_four.py` and `python -IB ../upper-band/replay.py`. The three remaining shapes are necessary candidates. Feasibility at the physical volume centroid remains open.
