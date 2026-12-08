# Four-vertex cuts of twelve-face Reshetov controls

Across the 91 starting solids, exactly **7,289** sets of four original vertices can be strictly cut off by one plane while retaining thirteen facets. The program constructs a rational cutting plane for every such set. All 7,289 controls are nondegenerate and have at least two stable facets. Exactly 60 have two. For 5,550 of the 7,289 sets, every convex body between the hull of the retained vertices and the starting solid has at least two stable original faces. The same argument certifies 4,351 of the 4,917 three-vertex paths. [Four-vertex family counts](SANDWICH.txt) · [Certified three-vertex paths](THREE-VERTEX-SANDWICH.txt)

The [transcript](REPLAY.txt) gives the count for each starting solid. Run `python -IBS replay.py` to reproduce the classification.

## Enumerating the possible cuts

An open cap of a polytope induces a connected subgraph on its vertices. Under a generic sufficiently small perturbation of a separating linear functional, every vertex except the unique maximizer has a strictly ascending incident edge. Following these edges from any removed vertex stays in the cap. A cutting plane with ties at retained vertices can be translated slightly toward the removed vertices, so the same set has a strict separator. All twelve original facets must survive if the cut body has thirteen. For a strict separator, this is equivalent to each original facet retaining at least one original vertex. Such a vertex has a relative neighborhood on its facet on the retained side.

There are 9,492 connected four-vertex sets that pass the facet condition. For each set label the four removed vertices positive and the sixteen retained vertices negative. A plane is a homogeneous four-vector of coefficients. Its cone of weakly sign-correct coefficients is pointed since the vertex coordinates affinely span three-space. A nonzero extreme ray therefore makes at least three independent vertex constraints tight. The verifier enumerates the planes through every independent vertex triple, takes both orientations, and matches sign masks. A strict separator exists precisely when each vertex has a strict sign on at least one compatible extreme ray. Summing a positive multiple of finitely many such rays produces a separator. If the list leaves a vertex zero, every element of the cone vanishes there. This excludes 2,203 sets. Rays with more than four positive or more than sixteen negative vertices cannot contribute.

## Testing a rational control

Each cap has as its vertices the four removed vertices and the intersection of the chosen plane with every edge that leaves this set. For strict cuts these intersections have the incidences determined by their edge and the new facet. To integrate the removed volume and its first moment, cone from one removed vertex over the opposite facet polygons, triangulating each polygon by a fan. Subtract the resulting integrals from the twelve-face body's exact integrals. In centroid-relative halfspaces with normals nᵢ and positive offsets hᵢ, the orthogonal foot on i strictly clears j when

    hⱼ (nᵢ · nᵢ) − hᵢ (nᵢ · nⱼ) > 0.

The replay tests all other planes for every facet using rational arithmetic. A single control per realizable set establishes the sample counts. The accompanying sandwich argument applies to whole families.

## Truncations with a fixed set of retained vertices

Let P be the original body and K the convex hull of the retained vertices. Every candidate cut body B satisfies K ⊆ B ⊆ P. The following argument permits any convex B in this inclusion. On an original face take the polygon spanned by its retained vertices. For an oriented polygon edge u→v and original outward normal n, choose the inward vector c = n × (v−u). The orthogonal projection of the centroid lies on the polygon's interior side of the edge exactly when L(x) = c·(x−u) is positive at the centroid. Strict positivity for every polygon edge guarantees a stable original face of B. Requiring at least two such original faces gives a family exclusion.

To lower-bound the integral of L on B, start with its integral on P and subtract an upper bound on the integral over P outside B. This is at most the integral of max(L,0) over the shell P outside K. The verifier adds the four omitted vertices back one by one. At each step, coning the visible boundary polygons of the current hull from the new vertex partitions the added region into tetrahedra with disjoint interiors. A visible supporting plane contains three retained vertices and has every current vertex on its inner side. The precomputed oriented triple planes therefore enumerate every visible face.

For a tetrahedron with vertex values t₀,…,t₃ of L, the uniform mean of max(L,0) equals one fourth of the third divided difference of x ↦ max(x,0)⁴ at these four nodes. Indeed the simplex integral representation of the third divided difference integrates the third derivative 24 max(x,0) over a barycentric simplex of volume 1/6. Repeated nodes use the derivatives of order up to three, for which this function is continuously differentiable through zero. All evaluations use rational arithmetic.

Run `python -IBS sandwich.py` for four-vertex cuts or `python -IBS triples.py` for three-vertex paths. The three-vertex replay prints each certified path, allowing direct comparison with the plane-specific certificates in [the path-cut replay](../thirteen-path-cuts/README.md).

## Every possible number of removed vertices

The verifier `python -IBS all_patterns.py` applies the same extreme-ray criterion to every sign mask simultaneously. It allows both signs on every zero vertex of a ray and records which constraints acquire a strict sign from any compatible ray. Across all 91 starting bodies, 55,979 masks admit a cut leaving thirteen facets. The possible numbers of strictly removed vertices are exactly 1 through 10. The enumeration reproduces the previously derived counts at sizes 1 through 4. With 5, 6, 7, 8, 9 and 10 removals the counts are respectively 8,867, 9,036, 8,422, 6,854, 4,372 and 1,672. These are counts of realizable sign patterns. The stability classifications above use their own centroid tests. [Counts by starting body](ALL-PATTERNS.txt)

Run `python -IBS all_sandwich.py` to test the convex hull criterion for all 55,979 sign patterns. The optional `--parallel` switch distributes the starting bodies across three processes. The proof covers **26,137** whole families, including 5,197 with five removed vertices, 3,448 with six, 1,899 with seven, 899 with eight, 323 with nine and 59 with ten. A certificate for a given removed set also applies to every subset, because restoring a vertex enlarges the inner hull. [All family counts](ALL-SANDWICH.txt)
