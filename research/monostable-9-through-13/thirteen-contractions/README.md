# Thirteen-face contractions of Reshetov's polar edges

Reshetov's Appendix A gives 14 face feet $n_i$ and support planes $n_i\cdot x=\|n_i\|^2$. Replace a pair of adjacent polar vertices $a_i=n_i/\|n_i\|^2$ and $a_j$ by their convex combination $a(t)=(1-t)a_i+t a_j$. The other twelve planes stay fixed. For every one of the 36 edges, every $0\le t\le1$ gives a bounded polyhedron with exactly thirteen active facets. The new polar point is exposed by a functional exposing the original edge. Each other original vertex retains a strictly exposing functional. Boundedness follows from the endpoint recession-ray checks and the union containment below. Translating Reshetov's original primal solid to its centroid makes a projective change of polar coordinates that maps each segment onto the corresponding segment, with a different parameterization. The family of physical solids is therefore the same up to translation.

**Certified result.** Every such contraction has at least two strictly stable facets in the Euclidean metric. The same conclusion holds throughout both of the following affine metric families, allowing uniform rescaling of the metric.

- All symmetric $M$ with $|M_{ij}-I_{ij}|\le1/20$, including every positive definite metric of condition number at most $21/19$ after scalar normalization.
- All positive diagonal metrics $M=\operatorname{diag}(d_1,d_2,d_3)$, for arbitrary positive $d_1,d_2,d_3$ in Reshetov's published coordinate axes. This includes all independent scalings along the three published coordinate axes.

For a primal affine image $P\mapsto TP$, the corresponding normal-space metric is $M=T^{-1}T^{-\mathsf T}$. These are continuous-family exclusions. The unrestricted affine search described below does not exclude arbitrary metrics.

## Exact interval argument

On a closed interval $s\le u\le t$, write $I=P_s\cap P_t$ and $U=P_s\cup P_t$. The linear dependence of the single moving halfspace inequality gives $I\subseteq P_u\subseteq U$. The checker enumerates rational vertices and integrates the tetrahedron volumes and first moments for $P_s,P_t,I$. It uses $V_U=V_s+V_t-V_I$. Any possible centroid of $P_u$ is a convex combination of $c_I$ and a point in the bounding box of $U$, with weight on the latter at most $(V_U-V_I)/V_U$. Rounding the six bounds outward encloses all centroids in an integer box scaled by $2^{26}$.

For facet $i$ written $n_i\cdot x\le h_i$ and centroid $c$, its foot after an affine image is strictly inside the halfspace of facet $j$ exactly when

$$
(h_j-n_j\cdot c)n_i^{\mathsf T}M n_i-(h_i-n_i\cdot c)n_i^{\mathsf T}M n_j>0.
$$

This expression is affine in $c$ and linear in $M$. For a fixed candidate stable facet it is linear in a moving competitor's homogeneous plane coordinates. For a moving candidate stable facet it is quadratic in its own coordinates. Endpoint tests and the mixed quadratic Bernstein coefficient give sufficient strict lower bounds throughout the interval. Using positively rescaled endpoint planes changes only the parameterization of their segment. The checker uses exact integer arithmetic for the tests, minimizing affine expressions over the centroid box. For the full metric box it subtracts $1/20$ times the sum of the worst absolute sensitivities of all six independent entries. For axial metrics it suffices to check the two endpoints of each metric interval. The Euclidean and metric-box leaves directly certify two strictly stable facets.

The full diagonal proof covers the trace-one metric simplex and the complete mixture segment with 18,688 leaves across all 36 edges. At each split, the verifier bisects either the mixture interval or one edge of the metric triangle. The metric is linear in the three diagonal entries, so it suffices to exclude a competitor at each triangle vertex. Every leaf supplies two nonempty, disjoint sets. The verifier enforces strict exclusion of all competitors outside each set, for every face inside that set. An independent replay checks these individual ordered pairs directly with integer inequalities.

The Euclidean proof uses 122 closed intervals. The six-parameter metric box uses 203, and the full positive axial family uses 782 parameter rectangles covering all 36 edges. For the axial proof, compactify with $r=\lambda/(1+\lambda)$. Retain every possible blocker edge not ruled out on a rectangle. Each leaf verifies two disjoint sets closed under all retained edges. Inside either set, choose a normal of maximum metric norm. Cauchy–Schwarz and distinctness of the centered polar normals give strict stability against all other normals in the set, and every competitor outside the set was strictly excluded. The physical conclusion only requires positive definite metrics, even though the bounding rectangles touch the singular limiting metrics. All proofs are independently replayable using standard-library Python. The midpoint cross-check separately reconstructs all 36 solids, checking the thirteen active facets, exact volume centroids, and stable counts.

## Numerical construction search

All 36 edges and 101 mixing parameters per edge were evaluated. All 3,636 Euclidean samples had between two and twelve stable faces. Subsequent SLSQP fits jointly optimized a continuous mixing parameter and five affine metric parameters in 212 successful candidate evaluations. Another 106 fits allowed two additional lateral corrections to the merged normal. The other twelve support planes were fixed throughout. All evaluations used the recalculated uniform volume centroid. No strict monostable example resulted. Three interior mixtures under rationalized affine transformations were checked exactly; their stable-face counts are two, four and three.

The two highest numerical scores were approximately $-1.45\times10^{-9}$ on the segment, and $-1.34\times10^{-9}$ allowing lateral motion. These are numerical indications only. The exact continuous claims above rely on the interval verifier.

Run the complete standard-library replay with `python -I -B run.py`. To rebuild the numerical search, compile `g++ -O3 -shared -fPIC geometry.cpp -o geometry.so`, then use `OPENBLAS_NUM_THREADS=1 python -B scan.py` and `OPENBLAS_NUM_THREADS=1 python -B optimize.py`. NumPy and SciPy are required for these two discovery programs.
