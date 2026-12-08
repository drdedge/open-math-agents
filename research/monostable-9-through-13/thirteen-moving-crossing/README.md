# A moving-plane path through facet disappearance

The initial homogeneous body has fourteen facets and one strictly stable facet, original label 10. The path ends with thirteen facets and two strictly stable facets, original labels 6 and 10. Monostability is already lost before facet 4 disappears in the certified crossing bracket.

| Parameter | Facets | Vertices | Strictly stable original labels |
| --- | ---: | ---: | --- |
| 0 | 14 | 24 | 10 |
| 21/512 | 14 | 24 | 0, 2, 6, 10, 12 |
| 169/4096 | 13 | 22 | 0, 2, 6, 10, 12 |
| 1 | 13 | 22 | 6, 10 |

Run `python -I -B replay.py` here. The replay uses the Python standard library and the existing exact centroid integrator. Each four-integer row of [path.json](path.json) gives the three numerators and positive common denominator of a polar point. At parameter t interpolate the start and end polar points linearly and impose aᵢ(t)·x ≤ 1. All face labels in the table use the original zero-based numbering. The checker matches the start to the [archived parent](../thirteen-facet-collapse/paired_control.json) up to a positive uniform scaling, integrates all four uniform centroids and checks every facet foot.

Throughout the closed bracket [21/512,169/4096], thirteen fixed directions strictly expose their respective retained polar points. Each comparison is affine in t and is checked at both endpoints. A retained tetrahedron contains the origin strictly throughout. The oriented volume of triangle (6,2,12) and point 4 changes sign once. Its cubic Bernstein coefficients are strictly increasing and its endpoint signs differ. The other retained points stay strictly on the interior side of this triangle. Four further determinant sign tests prove that the ray through point 4 intersects the relative interior of the triangle throughout. Thus point 4 is an exposed vertex before this crossing, lies in the triangle at the crossing and is interior to the retained polar hull immediately after it. The final endpoint has its own exact redundancy check. These computations establish the crossing and the four listed stability classifications on this path.
