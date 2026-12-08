# Every homogeneous convex prism has at least two stable faces

A prism here is a full-dimensional solid obtained by translating a convex polygon by a vector transverse to its plane and taking the convex hull of the two copies. A zero-thickness solid has zero three-dimensional volume and is outside this definition. Let a stable face mean that the orthogonal projection of the center of mass to its plane lies in its relative interior. The argument includes oblique prisms and permits a cap foot to lie on a cap edge.

## A planar centroid lemma

Let Q be a convex polygon with area centroid at the origin. Write r(θ) for its radial function and u(θ)=(cos θ,sin θ). If r(φ)<H and r(φ+π)<H, then r has at least two distinct local minima with values strictly below H.

The radial function has finitely many extrema and no constant intervals. Its restriction to each edge, parametrized by points on the edge, is distance from the origin. A vertex v cannot be a local minimum. The two vectors from v to its neighboring vertices generate a cone containing −v, since the origin is interior to Q. If their scalar products with v were both nonnegative, the scalar product of −v with v would be nonnegative. A radial local minimum therefore occurs in an edge interior at the perpendicular foot. Each such minimum is strict, and each edge has at most one.

Suppose there is only one local minimum below H, and measure angles from that minimum, at θ=0. It is the global minimum. Choose a regular level T strictly between this minimum and H so that the set {r>T} is nonempty and its closure lies in (0,2π) with angular length less than π. Here is why such a level exists. For every regular level below H and above the minimum, each component of {r≤T} contains a local minimum below H: the component has endpoints at level T, and it contains points strictly below T because T is regular. Its smallest value is therefore attained in its interior. Thus {r≤T} is a single closed arc and {r>T} is its complementary open arc. If max r≥H, take T between max(r(φ),r(φ+π)) and H. Neighborhoods of two antipodal angles lie outside {r>T}, so this arc has length strictly less than π. If max r<H, the assumed uniqueness implies there is just one maximum, since distinct global maxima separate local minima on the two intervening arcs. Taking T sufficiently close to the maximum gives the required short arc.

Write [a,b] for the closure of {r>T}, so 0<a<b<2π and b−a<π. For each regular t between min r and T, the closure of {r>t} is a single arc [a_t,b_t] containing [a,b]. Integrating u over the arc gives a positive multiple of its midpoint direction u((a_t+b_t)/2). All such midpoint angles belong to [b/2,π+a/2], since 0≤a_t≤a and b≤b_t≤2π. For t≥T every direction in {r>t} lies in [a,b].

The union of the two intervals [b/2,π+a/2] and [a,b] fits in an open semicircle. Indeed, all four differences between a possible right endpoint and a possible left endpoint are less than π. They are π−(b−a)/2, π−a/2, b/2 and b−a. Consequently one vector has strictly positive scalar product with every low-level arc moment and with every direction contributing at higher levels. For t<min r the full-circle shell moment vanishes. Polar integration now gives

    ∫_Q q dA = ∫₀^∞ t² (∫_{r(θ)>t} u(θ) dθ) dt.

The right side has strictly positive scalar product with the chosen vector. The interval min r<t<T already makes a strictly positive contribution, and the finitely many critical levels do not affect the integral. This contradicts the centroid assumption and proves the lemma.

## Applying the lemma to a prism

Choose z parallel to the prism edges and project the base orthogonally onto the q-plane. Translate the center of mass to the origin. Every convex homogeneous prism then has the form

    P = {(q,z) : q∈Q, |z−b·q|≤h},    h>0.

Indeed, the vertical fibers have constant length 2h and midpoint b·q after centering. Thus Q has area centroid zero. When b=0 the feet of both cap planes lie in the cap interiors.

Write e=b/|b| for b≠0. The two cap feet have projected coordinates ±Re, where R=h|b|/(1+|b|²). The side erected over an edge of Q has plane foot (p,0), where p is the planar perpendicular foot on its supporting line. If p lies in the edge interior and |p|<H=h/|b|, then |b·p|<h and the side face is stable. In particular R<H.

If both caps are stable, the conclusion follows. If exactly one cap is stable, the other cap's ray has radial value ≤R; the global radial minimum is ≤R<H and yields a stable side. If neither cap is stable, both opposite ray values are ≤R<H. The planar lemma then gives two distinct stable sides. This proves the assertion for all facet counts.
