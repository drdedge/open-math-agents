# Pyramids and bipyramids at their uniform-volume centroids

Four rational solids have minimum exactly two stable faces over their nondegenerate affine images.

| Solid | Facets | Stable labels of an attaining affine image |
|---|---:|---|
| Pyramid over a nonagon | 10 | 1, 5 |
| Pyramid over a dodecagon | 13 | 10, 12 |
| Bipyramid over a pentagon | 10 | 3, 4 |
| Bipyramid over a hexagon | 12 | 4, 7 |

Run `python -B replay.py` with the sibling `ten-affine-controls/` present. The checker verifies the apex geometry from integer polar coordinates, independently integrates the solid to find its volume centroid, verifies all 45 root exclusions, and checks four rational invertible factors attaining the stated minima. Translations and shears are included. For the pyramids the polar has a single vertex outside one polygonal plane. For the bipyramids the polar consists of corresponding vertices on two planes, each pair on a vertical line, with the top layer strictly above the bottom layer. Its two polygonal faces give the two primal apices. Each vertical quadrilateral face gives an equatorial vertex on the primal plane z=0, because the two corresponding polar points have identical horizontal coordinates and distinct heights.

## Right bipyramids over an arbitrary polygon

Let the base polygon have its area centroid at the origin in z=0, and let the apices be (0,0,1) and (0,0,−t), where t≥1. An arbitrary base and unequal heights are allowed. A common scaling sets the shorter height to one. The lower cap carries at least as many stable triangular faces as the base polygon has stable edges. In particular every such nondegenerate homogeneous bipyramid has at least two stable faces.

Write the base inequalities as u_i·x≤1. The two pyramid volumes are in ratio 1:t, so the solid's vertical centroid is (1−t)/4. After centering there the two families of polar vertices are

    T_i = 4(u_i, 1)/(3+t),
    B_i = 4(t u_i, −1)/(3t+1).

A stable planar edge i has u_i·u_j<|u_i|² for all j≠i. Consequently B_i·B_j<|B_i|² for j≠i. The horizontal multiplier of B is at least that of T, since t(3+t)≥3t+1. Their vertical components have opposite sign. Therefore B_i·T_j<|B_i|² for every j, including j=i. These strict inequalities put the projected volume centroid in the relative interior of the lower triangular face.

For completeness, the planar count follows directly from the centroid integral. Write R(θ) for the base radial function about its area centroid. A strict local minimum lies inside an edge and gives a stable face foot. At a convex vertex the one-sided radial derivative jumps downward, so a vertex cannot create a minimum. A polygon has no constant radial arcs. If it had just one minimum, at angle 0, it would also have just one maximum, at angle β in (0,2π). Every intermediate superlevel of R³ would be one interval (a,b) with 0<a<β<b<2π. Its integral of (cos θ,sin θ) has positive magnitude and angle (a+b)/2 strictly between β/2 and π+β/2. These integrals all have positive component in the direction π/2+β/2. Integrating over the levels contradicts the area-centroid identity ∫R³(θ)(cos θ,sin θ)dθ=0.

General shears can move the apex projections away from the base centroid. The four affine computations above apply to all shears of their particular inputs. The analytic argument covers all right bipyramids with their apices over the base centroid. The existing eight-face analysis also shows that a pyramid's base cannot be its unique stable face, independently of the polygon and of shear. Whether some different, oblique member of either family realizes one stable face remains open here.

The [central-symmetry theorem](CENTRAL.md) covers all shears and heights over centrally symmetric bases with at most eighteen sides. The [eccentricity criterion](ECCENTRIC.md) covers any number of sides when the lateral polar polygon meets its strip bound.
