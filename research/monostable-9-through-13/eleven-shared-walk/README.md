# What the off-diagonal slack equations add

For a homogeneous three-dimensional polyhedron at its centroid, write its facets as a_j·x≤1, their centroids as c_j, and the volume fractions of their cones from the origin as H_j. With row vectors a_j in A, define M_ij=H_j(1−a_i·c_j). The row sums are one, HᵀM=Hᵀ, and MA=−A/3. Direct multiplication gives 3M²+M=4·1Hᵀ. The construction below separates this last matrix equation from its diagonal, even when all exact longer return probabilities and all facet-point bounds are also imposed.

Run `python -I -B prism.py` with the standard library. It constructs an explicit convex rational nine-gonal prism, centers it using the polygon area centroid, and obtains its eleven distinct facet normals, facet centroids and cone masses. Its perturbed stochastic matrix L satisfies the exact row means, shared stationary masses, zero diagonal, the 10/27 and 4H_j caps, and the bounds H_j max_F(1−a_i·x) ≤ 3L_ij ≤ H_j(8+min_F(1−a_i·x)). The checker uses every vertex of every facet. Nevertheless the (0,4) entry of 3L²+L−4·1Hᵀ equals 336817/478886940000. The prism itself uses M. L is the spurious point of the relaxation.

The construction also applies in other shapes. Put B_j=H_j c_j so M=1Hᵀ−ABᵀ. Choose disjoint sets U,V admitting nonzero vectors u,v supported there with Hᵀu=Bᵀu=0 and vᵀ1=vᵀA=0. Any two sets of five labels admit these null vectors in dimension three. Four labels each suffice on the two planar side-facet groups used in this prism. Then N=uvᵀ satisfies MN=NM=N²=0 and has zero diagonal. L=M+εN has L^r=M^r for every integer r≥2. Its stationary mass and all source-row means are preserved. Strict off-diagonal entry bounds on the support persist for sufficiently small ε. The full matrix residual is exactly εN.

## A transferable convex inequality

For every convex function φ of a normal, the two-step identity and conditional Jensen give

    4 Σ_j H_j φ(a_j) ≥ Σ_k M_ik [φ(a_k)+3φ(−a_k/3)]
                       ≥ φ(−a_i/3)+3φ(a_i/9).

Indeed, multiply 3M²+M=4·1Hᵀ against the vector φ(a_j). In the two-step term the conditional distribution from intermediate k has mean −a_k/3. The second inequality applies Jensen to the convex function x↦φ(x)+3φ(−x/3). For φ(x)=max(0,w·x−t), an upper secant on each bounded source projection controls the left side. Either branch of each hinge gives a linear lower bound on the right. Taking w to be a facet normal turns these coordinates into Gram entries, suitable for the existing lifts of H_j and M_ik times the Gram matrix.

## Fixed-projection experiments

walk.py tests rational planar projections in points.json from ../eleven-two-centroid. Level 0 imposes the shared H and all source row means. Level 1 imposes the returning two-step equations using McCormick products, level 2 includes all off-diagonal equations, and level 3 additionally preserves every intermediate step's outgoing mass and two projected first moments. Commuting scalar products have one shared variable. The eight sampled controls 349, 350, 351, 352, 395, 396, 431 and 432 passed all four levels numerically. This numerical outcome establishes no feasibility certificate or whole-tree exclusion. To reproduce, run `OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 python -B walk.py 349 350 351 352 395 396 431 432` with SciPy installed.
