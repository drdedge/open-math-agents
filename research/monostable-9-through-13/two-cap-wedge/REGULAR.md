# Regular-base wedges have at least two strictly stable facets

Let Q be a regular n-gon, n≥7. Take the solid over Q between two affine graphs, with strictly positive separation on the entire polygon. The graphs can have any common shear and the height can be any positive value. **At least two facet-plane projections of its uniform-volume centroid lie strictly inside their facets.** In particular none of the regular 8-, 9-, 10- or 11-gon bases gives a monostable solid with 10–13 facets. Regularity is imposed in the physical plane perpendicular to the fibers. An arbitrary anisotropic deformation of that plane can take a solid out of this class.

## Bounds from two affine caps

Normalize the base incircle radius to one. Put α=π/n, choose the origin at the base center, and write e_j for its outward unit side normals. Rotational symmetry gives Cov(Q)=λI, where λ=(2+sec²α)/12. Indeed Q decomposes into congruent triangles joining the origin to each edge. In coordinates along one edge normal and tangent, its endpoints are (1,±tan α). The mean squared radius in this triangle is (3+tan²α)/6 by integration of degree-two monomials. Half this value is λ.

Normalize the thickness to have area mean one, so it is f(q)=1+v·q. Positivity on Q puts −v inside the convex hull of the unit normals e_j, so ρ=|v|≤1. Use the polar formulation in the README. Its horizontal volume centroid is c=λv. Write k=λρ, A=ρ/(1+λρ²), R=1/(1−k). Take any reference direction along v when ρ>0, and any assigned direction when ρ=0. The cap midpoint a in the polar plane is −A times this unit reference vector. The wall normals have planar norms at most R. If both caps are strictly stable we are done. Otherwise a cap is weakly blocked. A wall blocker gives |a±m|≤R by Cauchy–Schwarz, and an opposite-cap blocker implies |m|≤|a| by its disk inequality. Thus in either case |m|≤M=R+A.

If θ is the angle of a wall normal relative to v, the wall stays strictly stable against the other walls when

    k |sin θ| < tan α.

The left side is the tangential displacement of the planar centroid foot on the edge line, and the right side is its half edge length. Stability against both caps follows if

    |m·e_j| < G(θ),    G(θ)=1/(1−k cos θ)+A cos θ.

These conditions are sufficient even if a cap foot lies on its boundary.

## All n≥16

Choose the sign of m so that the smaller angle δ between m and v belongs to [0,π/2], and choose either side in the case of a tie or a zero vector. On the side of v away from m take the first two wall normals making a strictly positive angle β with v. The spacing is 2α, so each has 0<β≤4α≤π/4. Since δ≤π/2, |cos(β+δ)|≤cos β.

Both wall feet are strictly inside their base edges. Indeed, ρ≤1 and

    λ sin(4α)/tan α = (2cos²α+1)cos(2α)/3 < 1.

For the cap test, put b=cos β<1. Subtraction yields

    G(β)−M b = (1−b)(1−k(1+b))/((1−kb)(1−k)) > 0,

because λ<1/2. Hence |m·e_j|≤M cos β<G(β) for both selected walls.

## True regular polygons with 7≤n≤15

Run `python -B regular_exact.py`. The standard-library checker encloses the exact regular directions, with no replacement by rational polygon coordinates. By rotation and reflection the direction ψ of v relative to one fixed wall normal ranges over [0,α]. The unsigned direction δ of the shear can independently range over [0,π]. With angles measured in units of π in the checker, the initial parameter box is ρ∈[0,1], ψ/π∈[0,1/n], δ/π∈[0,1]. For each parameter box, it certifies at least two distinct labels j with

    k |sin(ψ−2πj/n)| < tan α,
    M |cos(δ−2πj/n)| < G(ψ−2πj/n).

The checker bisects any unresolved box and covers its shared boundaries. It encloses π using Machin’s arctangent identity and alternating rational series. Cosine monotonicity and rational Taylor enclosures give certified ranges on every angle interval. All arithmetic after these enclosures rounds outward. The number of accepted boxes for successive n=7 through 15 is 1054, 60, 27, 17, 16, 14, 19, 37 and 43.
