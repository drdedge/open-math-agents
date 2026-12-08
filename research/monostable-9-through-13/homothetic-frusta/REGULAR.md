# Homothetic frusta whose cap edges all have interior centroid feet

Let a homogeneous convex solid have two parallel polygonal caps and horizontal sections that interpolate the caps by positive homotheties and translations. Suppose the orthogonal foot of the cap's area centroid onto each edge line lies in the relative interior of that edge. Then the solid has at least two strictly stable facets. This holds for any number of cap edges, any positive cap ratio, any height, and any horizontal translation of one cap. Regular polygons and polygons circumscribed about a circle centered at the area centroid satisfy the hypothesis. It also holds on an open neighborhood of each such cap with fixed combinatorics, since all of the defining inequalities are strict.

Choose orthonormal axes parallel and perpendicular to the caps and put the solid's volume centroid at the origin. The area centroids of the sections depend affinely on height. Their area-weighted mean is the volume centroid, so their line crosses the section at height zero at its area centroid, the origin. Write this section as Q. For some planar vector d and scalar k, the section at height z is dz+(1+kz)Q, with 1+kz positive. Describe Q by its irredundant edge inequalities q_i·x≤1. The edge foot q_i/|q_i|² lies in the relative interior exactly when q_i·(q_i−q_j)>0 for every j≠i.

In these coordinates the lateral facet inequalities have unit right-hand sides and normals a_i=(q_i,h_i), with h_i=−d·q_i−k. The cap normals are c₊=(0,B) and c₋=(0,−D) for B,D>0, again using unit right-hand sides. For any one of these normals a, the foot is a/|a|². Thus strict stability means a·(a−b)>0 for all other normals b.

If the upper cap fails strict stability, some lateral height is at least B. Choose i maximizing h_i. For each other lateral facet j its slack against the foot of i, multiplied by |a_i|², is

    a_i·(a_i−a_j) = q_i·(q_i−q_j) + h_i(h_i−h_j) > 0.

The upper-cap slack is |q_i|²+h_i(h_i−B)>0. The lower-cap slack is |q_i|²+h_i(h_i+D)>0. This gives a strictly stable lateral facet in place of the upper cap. If the lower cap fails strict stability, choose i minimizing h_i≤−D. The same three formulas give strict positivity. If both caps fail strict stability their chosen lateral heights have opposite signs, so the two resulting stable facets are distinct. A strictly stable cap already contributes one facet. This proves the theorem, including boundary feet on cap facets of the solid.

## Quantitative neighborhood for affine images of a regular cap

Suppose the physical cap is a nonsingular planar linear image of a regular n-gon, with ratio κ of the map's larger to smaller singular value. The preceding theorem applies whenever

    (κ²−1)/(κ²+1) < sin(π/n).

Indeed its centered polar vertices are q_i=A u_i for regularly spaced unit vectors u_i, and A has the same singular value ratio κ (the polar map is proportional to the inverse transpose). Write AᵀA=mI+E, where m is the average of its eigenvalues and the operator norm of E is their half-difference. If D=|u_i−u_j|, then u_i·(u_i−u_j)=D²/2 and

    q_i·(q_i−q_j) ≥ D(mD/2−‖E‖).

Every chord has D≥2 sin(π/n), and ‖E‖/m=(κ²−1)/(κ²+1), giving strict positivity. The bound applies uniformly over the orientation of the singular axes relative to the polygon.

More generally, for any convex polyhedron with two parallel facets, decompose its other centroid-normalized polar normals as (qᵢ,hᵢ) in the same orthonormal frame. The extremal-height proof works whenever qᵢ·(qᵢ−qⱼ)>0 for all distinct lateral labels. Homothety above identifies these two-dimensional comparisons with the centroid feet of a single cap polygon.
