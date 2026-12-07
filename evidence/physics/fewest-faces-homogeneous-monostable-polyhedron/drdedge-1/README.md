# A certified lower bound of nine faces

The verifier prints the exact enclosure \([9,14]\) for the minimum number of faces of a nondegenerate homogeneous monostable convex polyhedron. It replays the seven-label exclusion and Reshetov’s 14-face witness, and excludes every rooted blocker tree with eight labels. The calculation uses integers and rational arithmetic. Its encoded payloads contain only certificate data. [Seven-label proof and reconstruction](https://github.com/lefttosolve2/open-math-agents/pull/222294) · [Reshetov’s construction](https://research.nvidia.com/publication/2014-03_unistable-polyhedron-14-faces)

## Covering the combinatorial cases

Put the volume centroid at the origin and write the solid as \(P=\{x:a_i\cdot x\le 1\}\) with one polar normal per face. Its polar is \(K=\operatorname{conv}\{a_i\}\). The foot on face \(i\)'s plane is \(a_i/\|a_i\|^2\). Nondegeneracy means an unstable face has a strict blocker \(j\) with \(a_i\cdot(a_j-a_i)>0\). Such an edge strictly increases the normal length, so a chosen blocker at each unstable face gives a rooted tree terminating at the unique stable face. Centroid symmetry gives \(-K/3\subseteq K\), equivalently \(-P/3\subseteq P\). For a shortest-path tree choose a parent of greatest dot product among the neighbors one layer closer to the root. Vertices more than one layer closer cannot block, and the selected parent beats or ties the other vertices in its layer. The verifier allows weak inequalities in all these comparisons.

For the first certificate families write \(X_{ij}=a_i\cdot a_j\). For each direction \(w\) specified as an integer combination of the normals, the inclusion gives \(w\cdot(a_i+3a_j)\le0\) for at least one \(j\). The checker visits every alternative at every split. Each leaf gives a nonnegative combination of the required linear inequalities whose negative coefficient matrix is positive definite. This is impossible for nonzero positive semidefinite \(X\). The 48 seven-label trees allow padding smaller objects with duplicates of the root and weak additional edges, preserving the polar hull. The eight-label replay covers 112 of the 115 canonical rooted trees with these inequalities and checks the three remaining trees by the lifted argument below. This covers the face counts without a simplicity assumption.

## Lifted face moments

Normalize so \(X_{00}=1\) at the root. Every normal has length at most one. Write \(s_i(x)=1-a_i\cdot x\), so \(0\le s_i\le4\) throughout \(P\). Let \(w_k\) be the volume fraction of the pyramid from the origin to facet \(F_k\), and let the expectation in the following expressions use uniform area on that facet. Set \(H_k=3w_k\), \(S_{ki}=H_k\mathbb E s_i\) and \(T_{ki}=H_k\mathbb E s_i^2\) for \(i=0,1\). The latter two moments vanish on facet \(i\). Centroid and cone integration give \(\sum H_k=\sum_k S_{ki}=3\) and \(\sum_k T_{ki}=3+5\operatorname{Var}_P(a_i\cdot x)\). Applying the divergence theorem to the polynomials \(1,s_i,s_i^2\) gives

\[
\sum_k H_k a_k=0,\qquad \sum_k S_{ki}a_k=-a_i,\qquad \sum_k T_{ki}a_k=-2a_i.
\]

Two one-dimensional moment bounds give \(10/3\le\sum_k T_{ki}\le6\). For the upper bound the cube root of the slack survival function is concave by Brunn–Minkowski. Compare it to the cube root of the survival function \((1-t/4)_+^3\), whose mean is also one. The survival difference changes sign at most once, from positive to negative, so the second moment is at most \(8/5\) and the variance at most \(3/5\). For the lower bound one may decompose the solid into pyramids from a point \(v\) of facet \(i\). The base-point mixture \(Y\) satisfies \(\mathbb E Y=-v/3\) and \(\mathbb E YY^{\mathsf T}=5\Sigma/3\), where \(\Sigma\) is the volume covariance matrix, by integrating the radial density \(3t^2\). Nonnegative variance of \(a_i\cdot Y\) and \(a_i\cdot v=1\) give \(a_i^{\mathsf T}\Sigma a_i\ge1/15\). The facet-volume cap \(H_k\le3/4\) also follows from slack survival. Its cube root has right derivative \(-w_k\) at zero by the facet area formula. The tangent bound on the survival integral gives \(1\le1/(4w_k)\).

The code uses the scaled Gram variables \(H_kX,S_{ki}X,T_{ki}X\). Taking inner products with the facet normals makes the divergence equalities linear in these variables. For every nonnegative scalar form \(h\) in the moments and the constant one, \(hX\) is positive semidefinite and satisfies every homogeneous linear Gram inequality. These scalar forms follow from the moment totals, the cap on \(H_k\), and averaging the pointwise inequalities \(s_i\ge0\), \(4-s_i\ge0\), \(4s_i-s_i^2\ge0\) and \((s_i-q)^2\ge0\). Every scalar moment is between zero and twelve, so all entries of the scaled Gram variables have magnitude at most twelve.

## Ray inequalities on facets

For each of the three remaining tree shapes there are explicit rays hitting known facets. Direction \(a_0\) reaches facet 0 because the root has maximal norm. Direction \(a_i\) reaches the designated parent for the chain children used by the verifier. For each such child, earlier layers cannot improve beyond the parent, the chosen parent maximizes the dot product in the preceding layer, the current layer contains only the child, and all deeper vertices are its descendants with smaller norms. Set \(D=a_p\cdot a_i>0\) at that parent \(p\). The point \(v=a_i/D\) is in \(F_p\).

Triangulate the facet from \(v\), and take either slack \(s_j\) or complement \(4-s_j\). If its values on the vertices of one triangle are \(d,b,c\in[0,4]\), with \(d\) at \(v\), its mean \(m\) and second moment \(t\) satisfy

\[
3m\ge d,\quad 2t\ge dm,\quad 2t\le(d+6)m-2d,\quad 8t+2dm\ge d^2+9m^2.
\]

The first three follow from the triangle moment formulas and \(b^2+bc+c^2\le6(b+c)\). The difference in the last inequality is \((b-c)^2/3\) on one triangle, and Jensen's inequality preserves it under averaging over the facet. The verifier applies rational tangents to both squares in the last inequality. Multiplying by the facet mass and \(D\) expresses all these rows linearly in the scaled Gram variables, because \(Dd\) is a linear combination of \(a_p\cdot a_i\) and \(a_j\cdot a_i\).

## Exact dual replay and upper bound

For each of the three trees, the compact payload gives signed equality weights, nonnegative inequality weights and positive definite integer test matrices for the positive semidefinite blocks. Exact elimination checks all matrix signs. The verifier reconstructs every row from the displayed formulas, combines them with integer arithmetic and bounds the remaining coefficients using \(X_{00}=1\) and the uniform bound of twelve. The resulting strict negative upper bound proves infeasibility. The payload was generated using numerical conic optimization and rational rounding. Validity relies on the exact sign and remainder checks.

The upper verifier constructs the intersection of the 14 integer support planes from Reshetov’s Appendix A, checks convexity and active faces, integrates the centroid by rational tetrahedron volumes, and evaluates all 14 stability margins exactly. The verification covers the claimed interval without an assumption on the true value between its endpoints.
