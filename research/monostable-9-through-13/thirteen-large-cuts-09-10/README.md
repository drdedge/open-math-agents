# Larger cutting-plane chambers on deletion (9,10)

Starting with the twelve-facet body obtained by deleting planes 9 and 10 in the Reshetov control, this replay treats single-plane cuts that preserve every old facet and remove at least seven original vertices. The census admits 98, 76, 46 and 14 masks for seven, eight, nine and ten removed vertices respectively. Ten is the largest realizable removal count on this body.

Every one of the 234 chambers has at least two strictly stable faces throughout. The retained-hull result previously covered 67. The remaining 167 are disjoint additions. Combined with the previously certified 402 chambers of sizes one through six, this excludes all 636 realizable one-plane removal masks on this starting solid.

| Removed vertices | Previously covered by retained hull | Coarse cone | Fine cone | Nested | Total |
|---:|---:|---:|---:|---:|---:|
| 7 | 26 | 70 | 2 | 0 | 98 |
| 8 | 23 | 51 | 1 | 1 | 76 |
| 9 | 14 | 29 | 1 | 2 | 46 |
| 10 | 4 | 10 | 0 | 0 | 14 |
| **Total** | **67** | **160** | **4** | **3** | **234** |

Run `python -IB cuts.py` in this directory. Each row of a size ledger gives the removed-vertex bitmask, proof stage, number of simplex visits in the successful stage and number of initial simplices. Stage 1 is the previously established retained-hull test, including certificates inherited from supersets. Stage 2 uses polarized cutting-plane bounds with the coarse grid and stage 3 uses the fine grid. Stage 4 allows additional subdivisions of the crossing-edge fractions. A zero stage records an unresolved chamber.

The unrestricted plane-ray census enumerates the masks independently of the proof. For each mask, the sum of its compatible cutting-plane rays strictly separates exactly the stated original vertices. At this particular plane the replay checks the volume and first moment of the retained body in two ways. First it subtracts the tetrahedra of the removed cap from the original volume and moment. It then triangulates every facet of the retained body about its own face center and cones each triangle to the mean of all retained vertices. The four rational totals agree.

For arbitrary planes in a chamber the cap contains the removed vertices and the tips of their crossing edges. Connectedness and trivalence give at most two more crossing edges than removed vertices. The cap triangulation uses a removed vertex as its apex and the surviving incidences to triangulate each opposite facet, exactly as in the five-vertex construction. On each plane simplex, interval arithmetic encloses the edge-tip locations and all required projected clearances. Disjoint forward-reachable sets of possible blockers force two distinct strictly stable facets. The positive-term support test includes contact with retained vertices whenever all thirteen facets survive. [Five-vertex proof](../thirteen-five-polarized-pilot/README.md)
