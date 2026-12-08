# Edge midpoints constrain shared facet moments

Let P have interior origin, volume V and inequalities aᵢ·x ≤ 1. Write cᵢ for the area centroid of facet i and Hᵢ for its area divided by V |aᵢ|. Thus Hᵢ/3 is its cone-volume fraction. For each edge e between facets i and j let mₑ be its midpoint, Δₑ = aᵢ−aⱼ and Wₑ = length(e)/(V |aᵢ×aⱼ|). For every affine function f,

    ∑ₑ Wₑ f(mₑ) Δₑ Δₑᵀ = ∑ᵢ Hᵢ (3f(cᵢ)−f(0)) aᵢ aᵢᵀ.

This identity is linear in the true edge and facet first moments once the normals are fixed. For f = 1−aₖ·x the edge weight is nonnegative and vanishes exactly on edges of facet k. The same Wₑ and mₑ occur for all source facets k.

## A sharp row covariance inequality

In the normalization hⱼ = Hⱼ/3 and Mₖⱼ = hⱼ(1−aₖ·cⱼ), substitution of the source slack into the tensor identity gives

    3 ∑ⱼ Mₖⱼ aⱼaⱼᵀ − ∑ⱼ hⱼ aⱼaⱼᵀ
        = (1/3) ∑ₑ Wₑ (1−aₖ·mₑ) ΔₑΔₑᵀ ⪰ 0.

The bound on the left uses only common masses, source weights and the normals. Taking its trace gives a linear cut in matrix lifts containing the products Mₖⱼ X and hⱼ X, where Xᵢⱼ = aᵢ·aⱼ. Specifically, 3 ∑ⱼ (MₖⱼX)ⱼⱼ ≥ ∑ⱼ (hⱼX)ⱼⱼ. The inequality also holds separately on each spatial direction.

For w ≠ 0, equality holds exactly when all aᵢ with i ≠ k have the same projection onto w. Indeed, edges with nonzero slack give the polar-hull graph after deleting vertex k, and each summand is a positive coefficient times (w·Δₑ)². This graph is connected. One elementary proof uses a linear functional with a unique minimum at k and distinct values at all other vertices. From each other vertex there is a strictly increasing edge path to the unique maximum, since the cone of incident edge directions spans its tangent cone. These paths avoid k. A pyramid with polar apex k and base perpendicular to w attains equality. In particular a tetrahedron already prevents any increase in the universal factor 1/3 relating the outgoing second moment to the stationary one.

## Elementary proof

Write f(x) = b + g·x. On facet i put p = aᵢ/|aᵢ|². For an adjacent facet j let tⱼ be the projection of aⱼ to the tangent plane of i. The outgoing unit conormal is tⱼ/|tⱼ|, and |aᵢ||tⱼ| = |aᵢ×aⱼ|. The planar divergence theorem for f times a constant tangent vector gives

    ∑ⱼ Wᵢⱼ f(mᵢⱼ) tⱼ = Hᵢ (g−(g·p)aᵢ).

Apply the same theorem to the tangent field f(y)(y−p). Its divergence is 2f(y)+g·(y−p) = 3f(y)−f(p). On the common edge, (y−p)·tⱼ = 1−aⱼ·p. Therefore

    ∑ⱼ Wᵢⱼ f(mᵢⱼ)(1−aⱼ·p) = Hᵢ (3f(cᵢ)−f(p)).

Subtract aᵢ times the second equality from the first. The local vector equation is

    ∑ⱼ Wᵢⱼ f(mᵢⱼ)(aⱼ−aᵢ) = Hᵢ [g+(b−3f(cᵢ))aᵢ].

Take the outer product with aᵢ on the left and sum over i. Each edge occurs in both orientations. The g term vanishes by the usual area-vector closure ∑ Hᵢaᵢ = 0. This proves the identity for every convex three-dimensional polytope, including nonsimple ones.

## An edge cut inequality at the volume centroid

Now assume zero is the volume centroid. For source k put f(x)=1−aₖ·x and Sᵢ=Hᵢ f(cᵢ). Define a symmetric matrix J with entries Jᵢⱼ=Wᵢⱼ f(mᵢⱼ) on edges for i ≠ j, zero at other off-diagonals, and row sums 3Sᵢ−Hᵢ. For every facet subset U the true edge and facet moments satisfy

    ∑ₑ crossing U Wₑ f(mₑ) ≥ (3−2Hᵤ) Sᵤ−Hᵤ+(4/3)Hᵤ²,

where Hᵤ and Sᵤ are sums over U. In particular U={k} gives the familiar Hₖ≤3/4.

For a simple polytope, vary the facet supports bᵢ near one while keeping the normals fixed. Write F for ∫ₚ f. Initially F=V. Its first derivative divided by V is S. Its Hessian divided by V is J. Indeed moving support j in its own direction changes the integral over facet i by its incident edge integral divided by |tⱼ| times the support displacement, giving the stated off-diagonals. Scaling all supports differentiates the facet-area factor r² and f(ry) to give J1=3S−H. For strict positivity one first adds a constant ε>0 to f, then passes to zero. Brunn–Minkowski applied to the four-dimensional body 0≤z≤f(x) over the varying supports gives concavity of F^(1/4) and hence J[u,u] ≤ 3(S·u)²/4. Translation by t adds aᵢ·t to support i, leaving every facet area and decreasing f by aₖ·t. In a direction u corrected by this translation the first derivative becomes S·u−τ and the Hessian becomes J[u,u]−2τ H·u, where τ=aₖ·t can be any real number. Optimizing the inequality over τ gives

    J[u,u] ≤ 2(H·u)(S·u)−(4/3)(H·u)².

Set u to the indicator of U and use the row sums. For a nonsimple polytope approximate by generic support perturbations and translate to its volume centroid, renormalizing the normals to unit supports. The edge terms of positive length, facet areas and centroids converge. Edges created by resolving a nonsimple vertex have lengths tending to zero. Nonparallel distinct fixed normals with an emerging shared edge have nonzero cross product in the limit. Parallel planes cannot share an edge in an approximating polytope with the same normal directions. This gives the same cut inequality in the limit.

## Exact comparison

Run `python -IB replay.py`. The checker takes 15 full-dimensional coordinate sets from the 12 named surviving ten-face tree controls, integrates each solid at its genuine centroid, and obtains its exact edge midpoints, facet centroids and masses. The tested tensor uses f=1 and all three coordinate functions. It then moves facet centroids inside their original facets while keeping the physical edge midpoints and masses. For every tested control the perturbed centroids violate at least one tensor entry.

Writing hᵢ=Hᵢ/3 and Mₖᵢ=hᵢ(1−aₖ·cᵢ), the perturbation preserves row and column constraints, including M1=1, MA=−A/3, hᵀM=hᵀ, zero diagonal, strict positivity on off-diagonals, the caps 10/27 and 4hᵢ, and 3M²+M=4·1hᵀ. The construction gives rank at most four by its formula. Indeed M1=1 and MA=−A/3 imply rank at least four because 1 and the three coordinate columns of A are independent. The true edge/facet coupling therefore adds a condition beyond the full first-moment Markov identity, even on the 12 survivor controls with genuine cone masses. Recentering the input solids changes their blocker relations. These tests separate constraints at specified centered solids and do not exclude a whole tree.


## The row bound separates rank-four stationary flows

The first replay case is the centered prism |x|, |y|, |z| ≤ 1 and |x+y|, |x−y| ≤ 19/10. Keep the genuine cone masses and move the two x-side facet centroids up by 9/10 and the two y-side centroids down by 9/10. Each assigned centroid remains in the relative interior of its own facet. The checker verifies all ten stochastic rows, their capped barycentric equations, common-mass stationarity, and the full two-step identity exactly. In the top source row, on the x-direction, three times the outgoing second moment is 542/3781, strictly smaller than the required stationary value 3620/11343. The compressed inequality therefore distinguishes this flow without requiring edge data in the test. The example also violates the separate known vertex bounds on facet centroids, so it does not establish independence from those bounds.
