# Seven unconditional support exclusions for tree 278

Run `python -BS replay.py` in this directory. All files needed for replay are local, and the verifier uses only the Python standard library. Assertions must remain enabled. The compressed data contains five Gram certificates and two compact facet-moment certificates.

The parent of vertex i+1 is entry i of (0,0,1,3,4,5,6,7). The root normal a₀ has squared norm one. A support case j minimizes a₀·aⱼ among all nine polar normals. Centroid asymmetry gives a₀·aⱼ≤−1/3. The verifier excludes j=0,1,2,3,4,5,8 independently. Cases 6 and 7 are outside this checkpoint.

For j=0,…,4, the checker forms the blocker, shortest-path, parent-maximization and root-minimizer inequalities. It verifies that a nonnegative linear combination has a negative definite coefficient matrix, contradicting the nonzero positive semidefinite Gram matrix.

For j=5,8, the variables are the physical Gram matrix and its multiples by cone masses Hₖ, first facet-slack moments Sₖᵢ and second moments Tₖᵢⱼ for i,j in {0,1,2}. The moment identities follow from volume centering and divergence. Triangulation of each facet from a known point gives its first- and second-moment inequalities. The supported directions are a₀ and −a₀, and a₃,…,a₈ supported on their respective parents. For each such child, all vertices at its depth or deeper are itself or descendants of smaller norm. A vertex above the preceding depth cannot block it, and the canonical parent maximizes its dot product in that preceding layer.

The case-8 model additionally uses Sₖᵢ≤6/5, ΣₖTₖᵢⱼ≥4/3, and 4 E(fg)≥f(v) E(g)+g(v) E(f) on a facet with a known point v and nonnegative affine slacks or complements f,g. The scalar caps use the normalized affine-product inequality E(fg)≥2/3 and the centroidal cone-volume cap in the four-dimensional body beneath an affine roof.

For each compact proof, integer elimination verifies the positive definite dual matrices, and integer summation checks the residual linear inequality. The positive residual gaps are 5,817,493 for j=5 and 31,799,099 for j=8. The latter includes the factor of 20 in its integral bound. The gap sizes are certificate-specific.
