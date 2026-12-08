# Root-minimum support exclusions using common facet gradients

Run `python -IBS replay.py` with the sibling research directories present. Each verified case excludes one facet label as a minimizer of the scalar product with the unique stable facet's polar normal in the specified canonical shortest-blocker tree. A tied minimizer is included. The Gram matrix varies freely in these tests.

The certificates exclude minimum support 4 in all eight tested trees, with canonical indices 706, 707, 712, 713, 715, 716, 717 and 718. In tree 718, the four-step angle bound requires a root-minimum support of depth at least four. Combining this with the certificates for supports 4, 8 and 9 leaves only 5, 6 and 7. All three remain open.

For a volume-centered polytope P, write a_i for the polar facet normals, s_i(x)=1−a_i·x, h_j for the cone-volume fractions, and μ_ij=h_j mean_j s_i. For each source set S define

    g(x)=min_{i∈S} s_i(x),     c_j=h_j mean_j g,
    p_i=Pr(s_i(X)=g(X))       for uniform X∈P.

Distinct source normals tie only on hyperplanes of zero volume. Therefore the p_i are nonnegative and sum to one. Each c_j is nonnegative, vanishes if j∈S, and satisfies c_j≤μ_ij for every i∈S. The total Σ c_j is at least 1/3 for two sources and 1/9 for three sources, by the [common mass inequality](../ten-edge-covariance/COMMON-MASS.md) applied to the actual boundary values of the minimum.

On each minimizing region, ∇g=−a_i. Integrating the gradient over those regions cancels the internal face contributions by continuity. The boundary term at facet j, divided by the volume of P, is 3c_j a_j because the facet lies at distance 1/|a_j| from the centroid. Consequently

    3 Σ_j c_j a_j + Σ_{i∈S} p_i a_i = 0.

For a pair of distinct sources, either minimizing region is the intersection of P with a halfspace through its centroid. Grünbaum's centroid halfspace theorem in dimension three gives p_i≥27/64 for both sources.

The model imposes the stated conditions simultaneously for S={0,3} and S={0,2,k}, with k recorded in each certificate. Each unknown scalar multiplies the same Gram matrix X of facet normals. For a nonnegative scalar or nonnegative linear expression the corresponding lifted matrix is positive semidefinite, and each homogeneous Gram shape inequality also holds on that matrix. Dotting the gradient identity with all ten normals makes it linear in the lifted coordinates. The remaining rows are the [capped facet-source and supported-ray inequalities](../ten-physical-roots/README.md) used in the existing physical first-moment model. The selector coordinates and common weights have absolute value at most one, so their independent lifted entries have absolute value at most X₀₀, as required by the inherited exact dual check.

The replay checks the sign of every scalar inequality multiplier, positive definiteness of each integer dual PSD block, and a final negative-definiteness certificate after charging the full rational residual on the bounded lifted coordinates. Numerical solver statuses play no role in these exclusions.

## Comparison with the earlier model

The `baseline/` cases were generated in this search by running the existing four-source `focused.model` from the physical-roots package with the same source labels and minimum support, omitting the common variables and gradient equations. Exact duals from that model also exclude support 4 of tree 706 and supports 8 and 9 of tree 718. Its solve for support 4 of tree 718 returned `AlmostSolved`; that numerical result supplies no exact feasibility assertion. These comparisons identify which exclusions can already be reproduced by the old model, independent of whether a former census had tested the branch.


## Numerical probes

All eight whole-tree probes allowed every Gram matrix and imposed capped first-moment source rows together with common PSD weights for the pair and triple. They returned numerical feasible or near-feasible solutions. At minima 5, 6 and 7 of tree 718, adding the gradient identities also yielded no exact exclusion. Two stronger calculations, one tracking each minimizing region separately on every facet and another testing the product of each minimum with each of its source slacks, returned feasible or near-feasible statuses at all three minima. For the other seven trees, a comparison with the constant function for sources 0 and 4 at minimum 5 likewise gave no exact exclusion. These statuses give neither realizations of a polytope nor rational feasibility certificates.
