# Outer intervals for strict ten-normal samples

`python -I -B replay.py` verifies every saved certificate with Python's standard library. Each copied input came from ../ten-gram-supports/planar-data. It consists of a parent array and ten integer pairs representing projected polar normals divided by 10⁸. weak_tree.py verifies that all ten opposite-source tests and the blocker inequalities are strict. Each proof file records exact mass/section exclusions; each open file records complete rational feasible solutions for all single sources the section model leaves open. Single-source feasible solutions may have different mass vectors. These tests classify samples and neighborhoods, not entire tree shapes.

For the interval result normalize the physical matrix G to G₀₀=1 and write V for the sample's planar normals. Choose the recorded pivot t with V_t=(a,b), b≠0. Suppose for every k, both |G₀k−V₀·V_k| and |G_tk−V_t·V_k| are at most ρ. Set U_k=(G₀k,(G_tk−aG₀k)/b). The coordinate errors relative to V_k are at most e₁=ρ, e₂=(1+|a|)ρ/|b|. These U are the normals of the central section parameterized by y↦y₁a₀+y₂(a_t−a a₀)/b, where a_i are the actual three-dimensional normals. All bounds hold for any other Gram entries. No smallness assumption is imposed on the components orthogonal to that plane.

For every nominal section vertex formed by i and j, write d=det(V_i,V_j) and y=((V_j₂−V_i₂)/d,(V_i₁−V_j₁)/d). Bounding the perturbation of the determinant gives

    Δ = e₁(|V_i₂|+|V_j₂|)+e₂(|V_i₁|+|V_j₁|)+2e₁e₂.

When Δ<|d| the coordinate errors of the actual intersection are at most (2e₂+|y₁|Δ)/(|d|−Δ) and (2e₁+|y₂|Δ)/(|d|−Δ). Interval evaluation encloses every facet slack there. A vertex contributes constraints only if every other slack has nonnegative lower bound. For its defining facets the slack is zero by construction. On this outer enclosure every feasible set of true physical masses satisfies every retained row. Coefficients of equality rows are adjusted in the weakening direction, using the nonnegativity of all mass variables, and the exact LP dual certifies infeasibility of the enclosing system.

The mass/section equations are also invariant under any common invertible linear map applied to the projected normals: the section polygon transforms by the inverse transpose, all slack evaluations agree, and the barycentric vector identities transform linearly. This extends the excluded sets to their complete origin-preserving linear images in a projection plane. Published radii are sufficient, not maximal.

The exact interval dual residual is bounded by a capped-simplex maximum. For the ten λ coefficients take the mean of the four largest. For each nine-entry source vector take its three largest coefficients with weights 10/27, 10/27 and 7/27. These bounds follow from normalization and coordinate caps and apply to every physical mass vector. The sum of these maxima is subtracted from the weighted right-hand side.
