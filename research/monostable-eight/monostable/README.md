# Eight faces in the homogeneous monostable polyhedron problem

The exact checks certify \(9\le F_{\min}\le14\). They exclude every shortest-path blocker tree on eight faces, in addition to the 48 weak blocker trees on seven labels. Duplicating the root pads a smaller polyhedron to seven labels without changing its polar hull. The upper bound is Reshetov’s 14-face construction. [Problem and verification contract](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron) · [Seven-face certificate and upper witness](https://github.com/lefttosolve2/open-math-agents/pull/222294)

## Exact eight-face exclusions

Place the volume centroid at the origin, write the solid as the intersection of halfspaces \(a_i\cdot x\le 1\), and take the polar \(K=\operatorname{conv}\{a_i\}\). Face \(i\) is unstable exactly when at least one other normal \(a_j\) gives \(a_i\cdot(a_j-a_i)>0\). The blocker \(j\) has strictly larger norm than \(i\). With one stable face, the selected blockers form a rooted spanning tree with the stable face as root. Centroid symmetry gives \(-K/3\subseteq K\), as in the seven-face proof.

Let \(d(i)\) be the shortest number of blocker steps from face \(i\) to the root. Among the faces of depth \(d(i)-1\), choose the one with the greatest dot product with \(a_i\) as the parent. For this tree, any vertex \(j\) with depth less than \(d(i)-1\) cannot block \(i\), and any alternative in the parent layer has dot product at most that of the chosen parent. These are additional linear inequalities in the Gram matrix. Every monostable solid admits this choice of tree, including when several parents tie.

For a fixed tree, set \(X_{ij}=a_i\cdot a_j\). Inclusion gives a disjunction for each \(i\) and integer vector \(c\). For some \(j\), \(w\cdot(a_i+3a_j)\le0\), with \(w=\sum_l c_la_l\). Each certificate visits all eight outcomes of a disjunction. At a leaf it forms a positive definite matrix as a nonpositive integer combination of the necessary trace-inequality matrices. A nonzero positive semidefinite \(X\) then gives a contradiction. All leaf checks use rational Schur complements. The checker independently enumerates the 115 possible shapes as multisets of rooted subtrees.

The first checker verifies 13,244 exact matrix inequalities and excludes 112 of the 115 shapes. In 104 of those cases the exclusion applies to every blocker choice. The other eight use the shortest-path inequalities. The three shapes that pass those tests have the following parent tuples, with entries specifying the parents of vertices 1 through 7 and vertex 0 denoting the root. The lifted Gram certificates below exclude heights five and seven.

| Height | Parents |
| --- | --- |
| 5 | (0, 0, 1, 2, 3, 5, 6) |
| 6 | (0, 0, 1, 3, 4, 5, 6) |
| 7 | (0, 1, 2, 3, 4, 5, 6) |

An eight-face example also cannot have a nontrivial rotational symmetry. Any symmetry fixes the unique stable face and preserves each shortest-path layer. Height six gives seven layers. With eight faces, six layers consist of a single face, which every symmetry fixes individually. A nontrivial rotation fixes at most two faces because the normals of individually fixed faces must be parallel to its axis.

## An eight-face example must be asymmetric

An orientation-reversing symmetry squares to an orientation-preserving symmetry, so it must be an involution. It fixes the stable-face normal, ruling out central inversion and leaving reflection in a plane. Such a reflection can only swap faces in the same shortest-path layer. The surviving trees of heights 5, 6 and 7 have at most two, one and zero swapped pairs, respectively.

If there is just one swapped pair, project all polar normals orthogonally to the mirror plane. The pair coalesces, and every chosen blocker edge survives. Edges starting at fixed normals have the same inner product margin. Edges from a swapped normal to a fixed normal gain the square of the removed component. A normal cannot be blocked by its own reflection, because their norms are equal. Projection also preserves the factor-three inclusion. The projected normals would supply a rooted blocker system with at most seven labels, contradicting the seven-face certificates. They can be padded to seven labels by duplicates with a weak edge to their original, as the seven-face certificates also exclude weak edges. If there are no swapped pairs, all the normals lie in the mirror plane, contrary to full dimension.

The two-pair case swaps 1 with 2 and 3 with 4 in the height-five tree. Let \(c_1\) and \(c_3\) be the signed normal components of those representatives perpendicular to the mirror plane. If \(|c_3|\ge |c_1|\), projection preserves the two edges from the second pair to the first as well, since \(c_3(c_1-c_3)\le0\). The same projected contradiction applies. In the remaining case, reflection invariance gives \(X_{ij}=X_{r(i)r(j)}\) in the polar Gram matrix, and \(\lVert a_1-a_2\rVert^2\ge\lVert a_3-a_4\rVert^2\). Adding these linear conditions, together with the root norm gap proved below, gives a certificate with 113 exact matrix checks. [Reflection verifier](reflection_check.py)

The verifier allows both the Gram equalities and the squared-spread comparison an error of \(X_{00}/1000\). This also excludes approximate mirrors that preserve shortest-path layers. Normalize the root to norm one and suppose a reflection \(R\) and a layer-preserving involution \(r\) have \(\|Ra_i-a_{r(i)}\|\le\eta=10^{-6}\) for every label. Replace each normal by \((a_i+Ra_{r(i)})/2\), moving each by at most \(\eta/2\). The Gram equality error in the original system is at most \(2\eta\). When there are two swapped pairs, if the original squared-spread comparison fails even with the allowed error \(1/1000\), the averaged system has \(|c_3|\ge|c_1|\), since the two squared spreads change by at most \(8\eta\) in total. Otherwise the exact verifier already rules it out.

In the cases handled by projection, averaging changes each blocker margin by at most \(2\eta\) and adds at most \(2\eta/3\) to the Hausdorff error in the factor-three inclusion. Projection to the mirror plane then preserves or improves those margins and coalesces any swapped pairs. If there are no swapped pairs, projecting alone could retain all eight labels. But all normals lie within \(\eta/2\) of the plane in that case, so this argument supplies the quantitative exclusion only when \(r\) has at least one swapped pair. The averaged root, which is in the plane, has norm at least \(1-\eta/2\) and remains largest by the root norm gap. After renormalizing, the errors stay below the \(10^{-5}\) budget of the seven-face verifier.

The same projection argument gives a test without a symmetry assumption. For every pair of normals, set \(u=a_j-a_k\) and project onto \(u^\perp\). The resulting set of at most seven distinct vectors has at least two vectors with strictly negative blocker margins against all other vectors in the projected set. Otherwise the weak blocker graph would have a unique sink, since every weak edge between distinct vectors strictly increases the norm. All vectors would reach that sink, contradicting the seven-face exclusion. In particular, for each pair \(j,k\), at least one edge \(i\to p\) of the original selected blocker tree must satisfy
\[
\|u\|^2\,a_i\cdot(a_p-a_i)
   < (a_i\cdot u)\bigl((a_p-a_i)\cdot u\bigr).
\]
Otherwise all selected margins would remain weakly nonnegative after projection. This is a necessary disjunction of quadratic inequalities in the original Gram entries.

## A three-dimensional obstruction and a stronger condition

The author of the seven-face proof posted eight planar polar points satisfying the two necessary conditions. I lifted those points to three dimensions with third coordinates \((0,0,100,36,100,-72,47,-100)\), keeping the posted integer \(x,y\) coordinates. The eight points are all vertices and \(-K/3\) is strictly inside \(K\). All seven blocker inequalities hold strictly, and the only stable face relative to the prescribed origin is face 0. The rank-three constraint therefore still permits the relaxed system. The lift realizes the first height-six tree listed above.

The dual has 12 simple vertices. Its exact volume centroid gives **five** stable faces, with zero-based indices 0, 2, 4, 6 and 7.

To incorporate the volume centroid, choose any primal vertex \(v\). Triangulate the facets that exclude \(v\) using their vertices and cone each triangle to \(v\). These tetrahedra tile the solid up to boundaries. The uniform centroid must be a convex combination of the tetrahedron centroids. If a single linear functional takes a strictly positive value on every \(v+u_1+u_2+u_3\), where the \(u_i\) are distinct vertices of a common facet excluding \(v\), the origin cannot be the uniform centroid.

The checker applies this test with apex at the intersection of planes 5, 6 and 7 and direction \((-100,-81,-74)\). For this interval check, divide the posted \(x,y\) coordinates by \(10^6\) and the lifted \(z\) coordinates by 100. This invertible linear change preserves whether the dual has centroid zero. Across a box of radius \(10^{-6}\) in every coordinate of these normalized normals, all 56 plane triples retain their feasibility status and all 38 apex-plus-base sums have projection above 100. This rules out the required centroid throughout the box with rational interval arithmetic.

There are now exact rational, full-dimensional realizations of the original relaxation for all three surviving trees. Each has strictly one stable face about the origin and each non-root face has exactly one blocker. These are all the canonical tree shapes admitted by the original two tests. The three actual solids have seven, five and five stable faces about their own uniform centroids, in order of tree height. [Witness checker](remaining_trees_check.py)

## A covariance test for homogeneous solids

Let \(\Sigma\) be the covariance of a uniform volume point \(X\) in a solid centered at the origin. For each vertex \(v\) and supporting normal \(a_i\) in the normalization \(a_i\cdot x\le 1\), the following inequalities hold.

\[
\Sigma \succeq \frac{vv^{\mathsf T}}{15},
\qquad
a_i^{\mathsf T}\Sigma a_i\le\frac35.
\]

For the first bound, decompose the solid into pyramids with apex \(v\). A volume point has the representation \(X=T v+(1-T)Y\). The random fraction \(T\) has the beta \((1,3)\) density and is independent of the random point \(Y\) on the opposite facets. The zero-mean equation gives \(\mathbb E Y=-v/3\). The second-moment equation simplifies to \(\Sigma=(3/5)\mathbb E[YY^{\mathsf T}]\). The nonnegative covariance of \(Y\) gives the bound.

For the second bound, take \(s=1-a_i\cdot X\). Its mean is one. The cube root of its survival function \(g(t)=\Pr(s\ge t)\) is concave on its support by Brunn–Minkowski. Both \(g\) and \(g_0(t)=(1-t/4)_+^3\) have integral one. Concavity and the value one at zero imply that \(g-g_0\) is nonnegative before their crossing and nonpositive after it. The support of \(g\) must end by \(4\), since a longer support would put \(g\) above \(g_0\) on \([0,4]\) and give a larger integral. Consequently \(\mathbb E s^2=2\int_0^\infty t g(t)\,dt\le 8/5\). Subtracting the squared mean yields the bound on \(\Sigma\).

The rational checker combines the upper and lower bounds with nonnegative weights. It verifies a positive definite matrix difference and a scalar contradiction throughout a box of radius \(1/2000\) about the original normalized witness. It also checks a second rational height-six realization that passes the covariance test. Its transformed polar lies between concentric balls of radii \(1/3\) and \(1\), and its blocker inequalities are strict in the physical metric. It has seven stable faces about the actual centroid. [Covariance checker](covariance_check.py)

### A two-sided variance bound and an obstruction to lifting

If a scalar projection of the uniform centered solid has support \([-a,b]\), its density \(f\) has concave square root by Brunn–Minkowski. Compare \(f\) with the density whose square root is a normalized tent vanishing at the endpoints and peaked at \((a-b)/2\). The peak lies in the support by centroid symmetry. The two densities have the same mass and mean. On each side of the peak, concavity of the difference of square roots gives at most one crossing, with \(f\) above the reference near each endpoint. If the densities differ, multiply their difference by the quadratic with those two crossing points as roots and integrate. The linear and constant terms cancel and the integrand is nonnegative. Consequently the actual variance is at least the tent variance, which is
\[
\frac{3a^2-2ab+3b^2}{40}.
\]
The formula follows by integrating the two quadratic density pieces. It improves the one-end lower bound when the supports are comparable.

To test all lifts of planar polar coordinates \(p_i\), allow arbitrary third coordinates. The primal's central section is \(Q=\{x:p_i\cdot x\le1\}\). A shear along the section, depending linearly on the third coordinate, preserves \(Q\) and the projected polar normals and makes the covariance block diagonal. The planar block \(S\) then satisfies \(p_i^{\mathsf T}S p_i\le3/5\), by the three-dimensional variance upper bound. A direction in the section has support at least as wide on the full solid as on \(Q\). The two-sided variance expression is coordinatewise increasing along line segments in the cone \(a\le3b,\ b\le3a\), so it also supplies lower bounds on \(S\) from any two certified section points with support magnitudes in that cone.

For the projected height-seven relaxed witness, rational interval checks combine two upper forms and two lower forms. The upper matrix combination dominates the lower combination, while the scalar bounds contradict it by more than ten with those weights. This rules out every volume-centered lift of the planar normal box of radius \(1/10000\), without fixing its third coordinates. [Section covariance verifier](section_covariance_check.py)

The covariance-normalized solver can impose this bound in the facet-normal and coordinate-axis directions. It also imposes \(\|v-w\|^2\le24\) for every pair of primal vertices, since the two-sided variance bound is at least the squared directional width divided by 40. These cuts strengthen the exact search formulation.

### Upper variance and covariance of facet slacks

There is also a two-end upper bound. Map the support interval to \([-1,1]\), and write the required mean in the new coordinates as \(s=(a-b)/(a+b)\). Choose \(|k|\le1\) so that the normalized density proportional to \((1+ky)^2\) has mean \(2k/(3+k^2)=s\); such \(k\) exists by the factor-three bound. The actual square root of the density minus the square root of the reference is concave, so their density difference has sign pattern negative, positive, negative. Equal mass and first moment then show that the actual second moment is at most the reference second moment by integrating against the quadratic with the two crossing points as roots. If the two densities differ, both crossings must be present, since a single crossing would contradict equality of first moments. The reference variance in these coordinates is \(1/3-(12-k^2)s^2/15\). Returning to the original coordinates gives the bound
\[
\operatorname{Var}(U)\le \frac{(a+b)^2}{12}-\frac{11(a-b)^2}{60}.
\]
The covariance-normalized solver uses actual support values for this inequality. It follows that the centrally symmetric core of the covariance-normalized polar lies in the ball of radius \(\sqrt{5}/3\), because a functional bounded by one in both directions has variance at most \(1/3\).

Two supporting normals also constrain their mixed moment. For any apex point \(v\in P\), let \(Y_v\) be the base distribution of the facet pyramids from \(v\), weighted by their volumes. Volume centering and radial integration give \(\mathbb{E}Y_v=-v/3\) and \(\mathbb{E}Y_vY_v^{\mathsf T}=5\Sigma/3\). The product \((1-a_i\cdot Y_v)(1-a_j\cdot Y_v)\) is nonnegative. Taking its expectation gives
\[
 (a_i+a_j)\cdot v+5a_i^{\mathsf T}\Sigma a_j\ge-3.
\]
Combining this with the two single-normal upper bounds yields
\[
\operatorname{Var}((a_i-a_j)\cdot X)\le (12-2h_P(-a_i-a_j))/5.
\]
The solver can impose the mixed moment inequality for every pair of normals and every primal vertex. After the covariance shear used for lifts, the projected difference variance can only be smaller than the full difference variance, and the opposing support of the sum can be lower-bounded using points of the section.

A second rational height-seven planar witness passes the single-normal upper bounds and the two-sided lower bounds in every direction. To replay this, partition the directions by the normals of the section edges and their opposites. On each of the 16 sectors the lower bound is a fixed quadratic form, whose difference from the proposed covariance is checked exactly on that sector. The mixed bound nevertheless excludes every centered lift with planar normals in the box of radius \(1/250\) around this second witness. The verifier uses the first and third normals and three interior section points to certify a positive gap greater than \(1/5\). [Section covariance verifier](section_covariance_check.py)

For a positive scalar \(t\), the same argument gives an upper bound \(3(1+t^2)/5-(2t/5)(h_P(-a_i-a_j)-3)\) on the variance in direction \(t a_i-a_j\). The rational replay applies this weighted form to all three original planar fixtures and excludes every centered lift throughout boxes of radii \(1/1000\), \(1/16000\) and \(1/100\), respectively. In three dimensions, nonnegative combinations of mixed and single-normal covariance inequalities also exclude the radius-\(1/1000\) boxes about the covariance-ball and facet-balance fixtures. [Projected boxes](section_covariance_check.py) · [Three-dimensional boxes](mixed_covariance_check.py)

The same tilted apical measure gives a local convex-hull constraint. The vector \(-v-5\Sigma a_i\) is the moment of \(Y_v\) weighted by three times the slack at face \(i\). The total mass is \(3+a_i\cdot v\) and the measure is supported on the facets excluding the apex and face \(i\), which has zero slack. Thus \(-v-5\Sigma a_i\) is a nonnegative combination of vertices on those facets with coefficients summing to \(3+a_i\cdot v\). The apex-specific covariance model adds this condition for the selected opposite face. More generally, because \(0\in P\), the cap \(\{v:a_i\cdot v\le-r\}\) lies in \(-5\Sigma a_i-(3-r)P\). In particular its diameter is at most \((3-r)\operatorname{diam}(P)\).

The tilted constraint also eliminates covariance entirely. Write \(-v-5\Sigma a_i=(3+a_i\cdot v)c_v\), with \(c_v\in P\); when the weight vanishes interpret the right side as zero. For two apexes \(v,w\), subtract and apply \(a_j\), using the bounds \(-r_j\le a_j\cdot c\le1\) for \(c\in P\) and \(r_j=h_P(-a_j)\). This gives
\[
h_P(a_j-r_j a_i)+h_P(-a_j-a_i)\le3(1+r_j).
\]
Using the weaker bound \(r_j\le3\) directly in the subtraction gives \(h_P(a_j-3a_i)+h_P(-a_j-a_i)\le12\). Section points lower-bound both supports for any lift. The rational checker uses this version to exclude five projected boxes, including larger neighborhoods of all three original relaxed fixtures. [Section verifier](section_covariance_check.py)

### A support bound omitting two facets

Choose the boundary point \(Y\) by weighting each facet by the volume fraction of its origin pyramid and then choosing a uniform area point on that facet. Write \(N=a_k\) when the point lies on facet \(k\). The divergence theorem gives \(\mathbb E[Nf(Y)]=\mathbb E[\nabla f(X)]/3\) for a scalar polynomial \(f\), where \(X\) is uniform in the solid. With \(f(y)=(1-a_i\cdot y)(1-a_j\cdot y)\), the expected gradient is \(-a_i-a_j\) by volume centering. The polynomial is nonnegative and vanishes on facets \(i,j\). Consequently,
\[
-a_i-a_j=\sum_{k\ne i,j}\mu_k a_k,\qquad
\mu_k\ge0,\qquad \sum_k\mu_k=3+5a_i^{\mathsf T}\Sigma a_j.
\]
The total mass uses \(\mathbb E[YY^{\mathsf T}]=5\Sigma/3\). The two individual variance upper bounds and the width-based variance lower bound for \(a_i-a_j\) give \(\sum\mu_k\le6-(5/2)\operatorname{Var}((a_i-a_j)\cdot X)\) and an explicit upper bound using the two directional support magnitudes. That lets the verifier separate \(-a_i-a_j\) from the scaled convex hull of zero and the other six normals by a rational functional. For a planar projection, feasible section points give support lower bounds that hold for every lift. The checker certifies four projected boxes and two full-dimensional polar boxes. The covariance-normalized SMT generator also has an option to impose the coefficient identities directly. It accepted a known centered prism with exact coefficients, and the first three focused runs with the new inequalities timed out. [Two-facet support verifier](pair_removal_check.py)

### Shared facet slack moments for every lift

The omission tests can share one positive semidefinite matrix per facet. On facet \(k\) use the vector \(s(Y)=(1,1-a_1\cdot Y,\ldots,1-a_8\cdot Y)\) and the matrix \(U_k=3w_k\mathbb E_{F_k}[ss^{\mathsf T}]\). Its slack row and column for facet \(k\) vanish. The inequalities \(0\le s_i\le4\) give the upper bounds \(s_is_j\le4s_i,4s_j\) and the lower bound \(s_is_j\ge4s_i+4s_j-16\). Thus all entries of \(U_k\) have magnitude at most twelve by \(w_k\le1/4\).

The sum of the matrices has constant entry three, constant-to-slack entries three, and slack-to-slack entries \(3+5a_i^{\mathsf T}\Sigma a_j\). The divergence theorem gives the independent vector equations \(\sum_k a_k(U_k)_{00}=0\), \(\sum_k a_k(U_k)_{0i}=-a_i\) and \(\sum_k a_k(U_k)_{ij}=-a_i-a_j\), with the subscripts \(i,j\) denoting slack coordinates in the last equation. Those equations remain valid after projecting every normal. After the covariance shear, subtracting the constant matrix with every entry three and the contribution of the planar covariance from the slack block of \(\sum U_k\) leaves a positive semidefinite matrix. This gives a semidefinite test whose only geometric input is the planar projection. Section points give lower bounds both on its directional variances and on the support terms in the mixed moments.

Exact interval dual certificates rule out every lift in six projected boxes. They combine linear rows and positive definite dual matrices, and then bound the rounding residual using the magnitude bound of twelve on all primal variables. In particular, they increase the certified radius about the harder height-six projection from \(10^{-13}\) to \(10^{-6}\) without enumerating the lift triangulations. [Facet moment verifier](face_slack_check.py)

The linear equations and inequalities alone also yield certificates. For a fixed slack-coordinate pair, group the residual coefficients across all facets. The corresponding entries in the moment matrices have total mass three when one coordinate is the constant. For two slack coordinates their total is at most six by Cauchy–Schwarz and the diagonal bounds. This gives a tighter rational residual estimate and removes the need to verify positive definite dual blocks. The linear certificates extend the harder height-six box to radius \(1/500\) and rule out neighborhoods of four surviving Gram projections. A projection can be selected by two rows of the physical Gram matrix, so each verified coordinate box has linear boundaries in the root-normalized Gram entries. This makes those exclusions available in an exact Gram branch search. [Linear and semidefinite replay](face_slack_check.py)

The projected linear system extends to cubic moments. For a multiset \(\alpha\) of slack indices let \(U_{k,\alpha}=3w_k\mathbb E_{F_k}\prod_{i\in\alpha}s_i(Y)\) and \(T_\alpha=\sum_k U_{k,\alpha}\). The total is three for degrees zero and one. For degrees \(m\ge2\) it is at most \(6\cdot 4^{m-2}\), by bounding any two factors with Cauchy–Schwarz and the remaining factors by four. A uniform volume point has the distribution \(X=RY\), where \(Y\) has the boundary mixture of facet weights \(w_k\) and \(R\) is independent with density \(3r^2\). Expanding \(s_i(RY)=1-R+R s_i(Y)\) and integrating yields, for any indexed multiset \(\beta\) of size \(m\),
\[
V_\beta=\mathbb E\prod_{i\in\beta}s_i(X)
=\sum_{J\subseteq\{1,\ldots,m\}}\frac{(|J|+2)!(m-|J|)!}{(m+3)!}\,T_{\beta_J}.
\]
Taking the divergence of a constant vector times the slack monomial gives \(\sum_k p_k U_{k,\alpha}+\sum_{j\in\alpha}p_j V_{\alpha\setminus j}=0\) for any linear projection \(p_k\) of the facet normals. Products of factors \(s_i\) and \(4-s_i\) give additional linear inequalities within each facet.

The exact verifier checks an interpolated planar projection that satisfies the linear quadratic system, and proves that the cubic system excludes every centered lift throughout a radius-\(1/500\) box about it. It checks a second cubic exclusion of the same radius around the original height-six lift chamber seed. These boxes use only projected coordinates. [Cubic moment verifier](slack_moment_check.py)

### Closing the height-five and height-seven trees with lifted Gram constraints

Normalize the physical Gram matrix \(X\) by \(X_{00}=1\) at the root. For each facet \(k\), take its mass \(H_k=3w_k\) and the first two moments \(S_k=U_{k,(0)}\), \(T_k=U_{k,(0,0)}\) of the root slack. They satisfy \(\sum H_k=\sum S_k=3\), \(\sum T_k\le6\), and \(S_0=T_0=0\). The pointwise slack interval yields \(0\le H_k\le3/4\), \(0\le S_k\le4H_k\), \(0\le T_k\le4S_k\) and \(T_k-8S_k+16H_k\ge0\). Introduce three scaled copies of \(X\) at each facet, corresponding to multiplication by \(H_k,S_k,T_k\). The divergence equations become linear in their entries by taking the inner product with each \(a_i\). For example, \(\sum_k S_k a_k=-a_0\) gives \(\sum_k(S_kX)_{ik}=-X_{i0}\).

For every nonnegative linear form \(h\) in the scalar moments and the constant, the corresponding block \(hX\) must be positive semidefinite. For each necessary linear Gram inequality \(L(X)\ge0\), the lifted constraint \(L(hX)\ge0\) also holds. This includes the blocker ordering, root norm gap, separation bounds and one of eight root support alternatives \(X_{00}+3X_{0j}\le0\). The alternatives cover every candidate by the factor-three centroid inclusion. All entries of the moment blocks have absolute value at most twelve, since each normal has norm at most one under this normalization.

For each root support alternative the certificate combines the equality rows, lifted inequalities and rank-one tests of the positive semidefinite blocks. The resulting form is strictly negative using \(X_{00}=1\) and the entry bounds. The eight proofs cover the entire height-five tree and use 2,638 integer terms. [Lifted Gram verifier](lifted_gram_check.py)

The height-seven proof also uses first and second moments of the slacks at faces 1 and 2. For any slack \(s_i\), the face moment of \((s_i-t)^2\) is nonnegative at \(t\in\{1,2,3\}\), and the total diagonal moment is at least \(10/3\) since the directional variance in direction \(a_i\) is at least \(1/15\). Some root alternatives are split further by testing the support of \(-a_i/3\) in a direction \(\sum_k c_k a_k\) with integer coefficients. The verifier checks all eight support outcomes of each such split. These certificates close the entire height-seven chain with 97,699 integer terms. [Lifted Gram verifier](lifted_gram_check.py)

### Closing the height-six tree

Choose \(j\) as the first index with \(X_{00}+3X_{0j}\le0\). The proof excludes indices 0 through 4 by the mass lift. For \(j=7\) the preceding indices give the necessary inequalities \(X_{00}+3X_{0k}\ge0\) for \(0\le k<7\). The lifted certificate excludes that case with 17,963 integer terms. For \(j=5\) or 6, choose \(k\) minimizing \(w\cdot a_k\), where \(w=a_0+a_1+a_3+a_4+a_5+a_6+a_7\). By centroid inclusion \(w\cdot(a_1+3a_k)\le0\). A second set of lifted certificates excludes every \(k\) except 2. [Root support cases](height_six_partial_check.py) · [Secondary support cases](height_six_support_check.py)

The last two cases share seven primal ray points. A ray with direction \(u\ne0\) reaches the facet \(F_p\) where \(a_p\cdot u\) is maximal, at \(v=u/(a_p\cdot u)\). The root direction \(a_0\) reaches facet 0. For each child \(i=3,4,5,6,7\), the ray \(a_i\) reaches its designated parent. Earlier layers cannot block it, the canonical parent maximizes the dot product in the preceding layer, and the later layers consist of its descendants with smaller norms. The ray \(-w\) reaches facet 2 by the choice of \(k\). If \(w=0\), the corresponding cleared rows vanish.

Triangulate the facet from its ray point. For a slack \(s\) or its complement \(4-s\), let \(d,b,c\in[0,4]\) be its values on the three triangle vertices, with \(d\) at the ray point. Its mean \(m\) and second moment \(t\) obey
\[
3m\ge d,\qquad 2t\ge dm,\qquad 2t\le(d+6)m-2d.
\]
The differences follow from \(m=(d+b+c)/3\), \(6t=d^2+b^2+c^2+db+dc+bc\), and \(b^2+bc+c^2\le6(b+c)\). Averaging preserves the inequalities across the facet. Multiplying by the positive denominator \(D=a_p\cdot u\) and by the facet mass makes every term a linear form in the existing lifted Gram entries, since \(Dd=D-a_i\cdot u\) for the slack of face \(i\).

For the chain edges \(3\!\!\to\!\!4\!\!\to\!\!5\!\!\to\!\!6\!\!\to\!\!7\) listed from parent to child, the polar child has its parent as the unique strict blocker. A linear objective that improves from a vertex of a polytope improves along an incident edge, so each of these pairs of primal facets meets. On either facet a triangle fan at a shared point gives \(d=0\) for the other facet’s slack. In each triangle \(m\le8/3\), \(t\le3m\), and \(8t-9m^2=(b-c)^2/3\ge0\). Jensen’s inequality preserves the squared-mean bound under averaging. The checker uses \(8t-18q m+9q^2\ge0\) at \(q=1,2,3\) as additional nonnegative scalar factors.

The two exact sums use 52,333 and 52,854 integer terms and rule out both remaining branches. The proof uses the area of each actual facet and applies equally to simple and nonsimple solids. [Ray moment verifier](height_six_ray_check.py) · [Complete bound replay](verify_bound.py)

### All lifts of a fixed height-six projection

A harder height-six planar projection passes numerical tests of simultaneous mixed covariance and width constraints. Label its eight planar polar vertices in cyclic order. For any full-dimensional lift, the upper and lower hulls triangulate this octagon and have disjoint internal diagonals. Indeed, along a shared internal diagonal the upper and lower piecewise-linear height functions would agree, whereas the fiber above each interior projected point has positive length. A vertical reflection exchanges the two triangulations. The verifier enumerates the 2,436 possible pairs up to that reflection, including triangulations of hulls with coplanar facets.

For fixed planar coordinates, remove the affine tilt of the heights so that the first three lifted heights have a common value. The remaining six variables describe that common height and five residual heights. For each triangle, Cramer's rule gives primal coordinates \((N_x,N_y,N_z)/D\), with \(N_x,N_y,D\) linear in the heights and \(N_z\) fixed. The upper and lower triangulations fix the sign of \(D\). The bounds \(-3\le a_j\cdot v\le1\) are linear inequalities after clearing this sign, and positive vertical scaling allows \(|D|\ge1\) in the chosen units. Exact Farkas certificates rule out 2,283 of the 2,436 chambers from those inequalities. In the remaining 153, replacing one support term at a time in the two-support inequality by its exact planar section lower bound gives further linear rows. Exact Farkas certificates rule out all 153, so this projection has no volume-centered lift.

The certificates also prove a coordinate box of radius \(10^{-13}\). To replay the perturbation bound, scale each lift so the largest residual height has magnitude one, leaving the common height in \([-1,1]\) because the polar contains the origin. For a primal point all differences of normalized facet evaluations are bounded by four. Using the two differences of the first three normals bounds both horizontal coordinates by \(48/d_0\), where \(d_0\) is their planar triangle determinant at the center of the box. A normal with maximal residual height then bounds the vertical coordinate by \(4+288/d_0\). If \(d_{\min}\) is the smallest planar triangle determinant, all actual \(|D|\) are therefore at least \(d_{\min}/(2(4+288/d_0))\). This uses the bound \(24\rho\) on how far an area determinant moves under a coordinate perturbation of size \(\rho\). The linear forms \(D\) and \(a_j\cdot(N_x,N_y,N_z)\) change by at most \(96\rho\) on the normalized height box. For the cap rows, a section point of the original projection scaled by \(1/(1+\rho B)\) remains feasible, where \(B\) is that section's largest coordinate \(\ell_1\) norm. The verifier uses these estimates to keep the Farkas residual smaller than the negative weighted right-hand side throughout the box. [Lift-chamber verifier](lift_chambers_check.py)

## Exact formulation of the remaining decision

The existence question can be restricted to simple polyhedra. The eight faces and all stable or unstable classifications persist under sufficiently small perturbations of the supporting planes. The volume centroid varies continuously, and the required classifications give strict inequalities. Generic perturbations make every vertex incident to three facets. Rational perturbations are available in the same open neighborhood.

The polar of a simple eight-faced solid has eight vertices and triangular facets. The topology enumerator gives 14 incidence types by reversing edge contractions. A triangulated sphere larger than a tetrahedron has a contractible edge. When there are separating triangles, choose an innermost separating triangle and an edge incident to an interior vertex. No nonfacial triangle can contain that edge, by the choice of region. When there are no separating triangles, every edge satisfies the link condition for contraction. Reversing a contraction splits one vertex along two vertices of its cyclic link. The enumerator tries every such split and identifies isomorphic incidence lists.

For each topology, the polynomial formulation takes eight polar normals and twelve primal vertices. It constrains every vertex to be feasible and exactly incident to its three designated independent planes. A strictly positive dependence of the spanning normals ensures boundedness. A three-dimensional convex polyhedron with eight faces has at most twelve vertices by Euler's formula and the minimum vertex degree of three, so these twelve vertices are exhaustive. Each facet is triangulated in the order prescribed by the topology.

The covariance bounds allow affine coordinates in which the primal lies inside the ball of radius three, its polar lies inside the unit ball, and the primal covariance is \(3I/5\). The program imposes both the centroid and the covariance through tetrahedral moments. For a tetrahedron with vertices \(0,u,v,w\), its first moment per unit volume is \((u+v+w)/4\). Its second moment per unit volume is

\[
\frac{(u+v+w)(u+v+w)^{\mathsf T}+uu^{\mathsf T}+vv^{\mathsf T}+ww^{\mathsf T}}{20}.
\]

A positive definite metric represents the Euclidean inner product of the physical solid after this affine normalization. The system requires a stable face and a strict blocker for each other face. To find a blocker it suffices to test neighboring primal faces, since a point outside a face polygon violates one of its edge half-planes. The fourteen systems are an exact real-algebraic decision formulation. The geometry equations admitted a known centered prism in a solver check. A first cvc5 run timed out on all fourteen full systems and established no feasibility verdict. [Topology enumerator](topology_reduce.py) · [Polynomial formulation](centroid_system.py)

## Facet balance as a smaller necessary system

For the facet \(F_i\), let \(c_i\) be its area centroid, \(w_i\) the fraction of the solid's volume in the pyramid from the origin to \(F_i\), and \(b_i=w_i c_i\). Uniform volume centering and the divergence theorem give

\[
\sum_i w_i=1,\qquad
\sum_i b_i=0,\qquad
\sum_i w_i a_i=0,\qquad
\sum_i a_i b_i^{\mathsf T}=I/3.
\]

The centroid of the pyramid is \(3c_i/4\), which gives the second equality. For the third and fourth, use \(3Vw_i=\operatorname{area}(F_i)/\|a_i\|\) and apply the divergence theorem to constant and linear vector fields. Facet incidence gives \(a_i\cdot b_i=w_i\) and \(a_j\cdot b_i<w_i\) for \(j\ne i\). These are linear equations and inequalities in \((w_i,b_i)\) once the polar is given.

The rational Farkas checker verifies infeasibility of these conditions on all four relaxed examples above, allowing weak inequalities for the off-diagonal constraints. The check uses an exact nonnegative combination of linear rows that reduces to \(0\le -1\). A fifth rational polar satisfies all the facet-balance inequalities strictly where required and realizes the height-six blocker tree. Its actual volume centroid makes five faces stable. The facet-core condition \((3c_i-v)/2\in F_i\) for every vertex \(v\) of \(F_i\) supplies an additional exact exclusion of this example. Facet balance by itself still leaves a gap. [Facet-balance checker](facet_balance.py)

There is also a compact coordinate formulation for an entire tree. Choose a polar triple with maximum absolute determinant and map it to the coordinate basis. Cramer's rule bounds all other polar coordinates by one in absolute value. The balance identities imply that \(w_i-a_j\cdot b_i\) are convex coefficients representing \(-a_j/3\). They therefore bound each coordinate of \(b_i\) between \(-3w_i\) and \(w_i\). In addition \(w_i\le1/4\). For the slack survival function used above, the derivative at zero is \(-3w_i\) by the area of the supporting facet. Its cube root is concave and bounded above by the tangent \(1-w_i t\) on its support. Integrating yields \(1\le 1/(4w_i)\).

The compact system combines these inequalities with the canonical blocker constraints for one tree. It covers all 56 possibilities for the basis triple. Infeasibility would exclude the tree. A feasible point would still need to satisfy the actual volume moments. [Compact formulation](balance_system.py)

The exact topology generator also has a `--relax-volume` option. It allows independent positive tetrahedron weights while retaining the first and second moment equations, the facet cone-volume caps and the facet-balance identities. Infeasibility of this system would exclude that incidence type. The geometry equations passed a prism check with the relaxed weights fixed to the known exact volume fractions. The first cvc5 run again timed out on all fourteen full instances.

## Centroid asymmetry and the geometry of an eight-face candidate

The centroid asymmetry of a centered solid \(P\) is the smallest \(s\) for which \(-P/s\subseteq P\). Polarity preserves this number. The two additional sets of tree certificates use the same support disjunction with rational factors in place of 3. Across all three remaining shapes they prove that an eight-face example would require asymmetry greater than \(11/4\). The height-five and height-seven trees actually require asymmetry greater than \(14/5\).

The focused certificates locate a face exhibiting asymmetry greater than \(11/4\). For the labeled trees above it can be taken from \(\{0\}\), \(\{0,1\}\) or \(\{0,1,2\}\), respectively. For the remaining height-six tree the verifier uses only support tightenings at faces 0 and 1. [Asymmetry verifier](asymmetry_check.py)

This excludes every eight-face prism, including oblique prisms. A prism is an affine image of a planar region times an interval. After centering, the planar region has asymmetry at most two by the area centroid bound, and the centered interval is symmetric.

### Frusta with a stable base

Consider an eight-face frustum cut from a pyramid by two planes parallel to its base. Measure distance from the apex in units of the distance to the wide base. The cross-section at distance \(s\) has area proportional to \(s^2\), with \(t\le s\le 1\), where \(0<t<1\). The volume centroid's distance from the apex is
\[
V=\frac34\frac{1-t^4}{1-t^3}=\frac34(1+k),\qquad k=\frac{t^3}{1+t+t^2}.
\]
Write \(H=1-V\) and \(h=V-t\) for the distances from the centroid to the wide and narrow bases. The wide base is closer: \(2(1+t+t^2)(h-H)=(1-t)^2(1+t)>0\). Its polar normal \(a_-\) therefore has larger norm than that of the narrow base. If a base is the unique stable face, it must be the wide base, since the stable root has the greatest polar norm. The narrow base is then blocked by some lateral face, since the two base normals point in opposite directions. Thus the largest lateral normal \(a\) has greater norm than the narrow base normal and must be blocked by \(a_-\).

Let \(v\) be the pyramid apex in centered coordinates. The lateral normals lie in the plane \(x\cdot v=1\), which contains \(c=-(H/V)a_-\). The base area centroid and the volume centroid are on the line from the apex through the centroids of the parallel cross-sections. Projecting the lateral normals onto the base tangent plane, with a common rescaling, therefore gives the polar of the wide base about its area centroid. The factor-two centroid bound in that plane gives \((3c-a)/2\) in the convex hull of the lateral normals.

If the wide base has asymmetry greater than \(11/4\), then \(h/H>11/4\) implies \(29t^2+14t-1<0\), so \(t<1/15\). Set \(q=3H/V=(1-3k)/(1+k)\), which exceeds \(499/500\). Write \(R=\lVert a_-\rVert\) and \(m=\lVert a\rVert\). The vector \((3c-a)/2=-(a+q a_-)/2\) has squared norm greater than \((1+2q)m^2/4+q^2R^2/4\), by the blocker inequality. The root norm gap gives \(m^2<99R^2/100\). Consequently this squared norm exceeds \(m^2\), since \(q^2-(99/100)(3-2q)\ge511/250000>0\). This contradicts maximality of \(m\) among the lateral normals. In particular, the height-five blocker tree cannot occur in an eight-face frustum whose stable face is a base.

Thick truncations also fail the global asymmetry bound, regardless of the stable face. A lateral support functional has apex value one, so its minimum occurs on the wide base. Its centroid value on that base is \(-H/V\), and the planar factor-two bound gives minimum at least \(-2-3H/V\). If \(t\ge1/2\), then \(k\ge1/14\), so every lateral face has asymmetry at most \(41/15<11/4\). The wide base has asymmetry at most \(11/4\) by the quadratic test, and the narrow base has asymmetry \(H/h<1\). Hence no eight-face frustum with \(t\ge1/2\) is monostable.

### Frusta with centrally symmetric bases

Central symmetry of the base makes the lateral polar polygon centrally symmetric about \(c=-b a_-\), where \(b=H/V>0\). The reflection of a lateral normal \(a\) within that polygon is \(a'=2c-a\). The wide base cannot be the stable root. If it were, the greatest-norm lateral normal \(a\) would be blocked by \(a_-\), as above. That makes \(a\cdot c<0\), so \(\|a'\|^2-\|a\|^2=4(\|c\|^2-a\cdot c)>0\), a contradiction. The narrow base also cannot be the root because its normal is shorter than the wide base normal.

Let \(a_0\) be a hypothetical lateral root. Its distinct lateral partner \(2c-a_0\) has smaller norm, which implies \(a_0\cdot c>\|c\|^2\). In particular \(a_0\cdot a_-<0\), so the root cannot block the wide base. The symmetry of the base improves the lateral support asymmetry bound to \(1+2b\le5/3\). The wide base must therefore exhibit the asymmetry greater than \(11/4\). The depth restriction for a face of this asymmetry rules out heights 5 and 6 and puts the wide base at depth exactly 2 in height 7.

The height-seven tree is a chain with strictly decreasing norms by depth. Its depth-one normal \(a_1\) blocks the wide base and is lateral, since the narrow base cannot block the wide base. Thus \(a_1\cdot c<0\), and \(2c-a_1\) has greater norm than \(a_1\). It must be the root, as \(a_1\) has the second-largest norm. But \(a_1\cdot((2c-a_1)-a_1)=2(a_1\cdot c-\|a_1\|^2)<0\), so that root cannot block \(a_1\). This excludes all eight-face frusta over centrally symmetric bases, including oblique pyramids cut by planes parallel to their base.

### Apex decomposition

Take the face with the indicated asymmetry and a vertex \(v\) opposite it, where \(a\cdot v=-r\) and the face has \(a\cdot x=1\). Decompose the solid into pyramids with apex \(v\). If \(Y\) is a point on their bases sampled with the corresponding volume fractions and uniform facet-area probabilities, then \(\mathbb E Y=-v/3\). The expected signed distance of \(Y\) from the supporting plane, divided by the full width, is therefore
\[
\frac{\mathbb E(1-a\cdot Y)}{1+r}=\frac{3-r}{3(1+r)}.
\]
It is less than \(1/45\) at the certified general threshold and less than \(1/57\) for the two stronger cases. In a simple eight-face solid at most five facets are available as bases of this decomposition. Some facet's pyramid carries at least a fifth of the volume. On a planar facet the mean of a nonnegative affine function is at least a third of its maximum. Thus every vertex of that facet lies within the nearest third of the full width from the opposing supporting plane.

If the stable face itself has asymmetry exactly three, the same expectation is zero. All positive-volume bases of the apex decomposition lie in that supporting plane, so the solid is a pyramid with the stable face as base. This is impossible for a homogeneous monostable pyramid. Write \(a_0\) for the base's polar normal and \(v\) for the apex. Then \(a_0\cdot v=-3\), and every lateral polar normal \(a_j\) satisfies \(a_j\cdot v=1\). The base centroid is \(-v/3\). On translating the base to its centroid, its polar is proportional to the orthogonal projection of the convex hull of the lateral normals onto the base plane. Its asymmetry is at most two. Lifting back to the plane \(a\cdot v=1\), this puts \(-(a_j+a_0)/2\) in the convex hull of the lateral normals. Choose the lateral normal \(a_j\) with largest norm. It cannot be blocked by another lateral normal, so monostability would require \(a_j\cdot a_0>\lVert a_j\rVert^2\). In that event
\[
\left\lVert-\frac{a_j+a_0}{2}\right\rVert^2
=\frac{\lVert a_j\rVert^2+\lVert a_0\rVert^2+2a_j\cdot a_0}{4}
>\lVert a_j\rVert^2,
\]
contradicting its membership in the lateral hull.

The apex-specific formulation fixes an opposing face and a vertex, rotates the vertex onto a coordinate axis, and applies the concentration inequality. The deep-blocker option also applies the focused face-depth bound and the strict asymmetry-three exclusion for the stable face. A tree-height option enforces the complete distance profile of one of the three surviving shapes. The fourteen incidence types have 362 vertex-face pairs up to incidence symmetry. These are necessary conditions on a case and still leave its feasibility to be decided.

## Separation and the stable face's norm gap

The seven-face certificates have a quantitative margin. Normalize the root polar vertex to norm one. In a putative group of seven vectors of norms at most one containing that root, allow an error at most \(\epsilon\) in each blocker inner product and allow \(-K/3\) to lie within distance \(\epsilon\) of \(K\). In a support split with \(w=\sum_i c_i a_i\), this incurs an error at most \(6\epsilon\|c\|_1\) in the trace inequality. A tree edge incurs an error at most \(2\epsilon\). At each leaf let \(S\) be the sum of these integer error coefficients weighted by the leaf multipliers. The verifier checks \(D-\epsilon S e_0e_0^{\mathsf T}\succ0\) for \(\epsilon=1/28000\). The inner product of \(e_0e_0^{\mathsf T}\) with the Gram matrix is one by root normalization. This uses the original seven-face certificate branches with two leaves reweighted. [Separation verifier](separation_check.py) · [Original certificates and authorship](https://github.com/lefttosolve2/open-math-agents/pull/222294)

In an eight-vector configuration with \(-K/3\subseteq K\) and a weak blocker tree, these comparisons give the following bounds after normalizing the root to norm one.

- Every two polar vertices have distance greater than \(s=\epsilon\). If two vertices are closer, retain one whose path to the root avoids the other, and redirect the deleted vertex's incoming edges to the retained one. This keeps a path to the root from every retained vertex. Only targets move, so the blocker margins change by at most \(s\). The smaller hull is within \(s\) of the original hull, and its negative third lies in the original hull.
- Every polar normal has norm greater than \(\epsilon/4\). A smaller normal has a descendant leaf no larger in norm. Upon deleting that leaf, the remaining hull is at distance at most three times the deleted norm from zero. Otherwise the opposite support function would violate the original factor-three inclusion. Thus the deletion moves the hull by at most four times the deleted norm and keeps every retained blocker edge.
- Every vertex has distance greater than \(\mu=s^2/4\) from the hull of the others. If a nonroot vertex \(b\) were within \(\delta\le\mu\) of a convex combination \(\bar b\) of the others, delete it and allow an error of \(s\) on blocker edges. If any retained vertex cannot reach the root with these edges, choose one of largest norm among them, say \(x\). Its original parent must have been \(b\). A retained vertex \(y\) that cannot reach the root has \(-x\cdot(y-x)\ge\|y-x\|^2/2\), which is at least \(s\|y-x\|/2\) by pair separation. For a vertex that can reach the root the left side exceeds \(s\), so the same bound holds. Averaging gives \(-x\cdot(\bar b-x)\ge (s/2)\|\bar b-x\|\ge (s/2)(s-\delta)\). The original blocker edge to \(b\) bounds the left side by \(\delta\), a contradiction. All retained vertices must therefore reach the root. The root itself is at distance at least \(s^2/2\) from the hull of the others, because their squared norms are at most \(1-s^2\).

If the normals are within \(\mu/2\) of a common plane through the origin, their orthogonal projections are still eight distinct extreme points. Otherwise a projected convex relation would lift to a convex relation with error at most \(\mu\). In the primal this says that the corresponding centroidal plane cuts all eight faces. In a simple solid its section crosses the facets in a cycle, which gives a Hamiltonian cycle in the polar graph.

The metric cannot approach rank one after physical normalization. Project all polar normals onto the line of the root and write \(b_i\) for their perpendicular residuals. The support condition supplies a vertex with signed projection at most \(-1/3\). From that vertex to the root, norms never decrease and there is a blocker edge crossing zero projection. Across that edge the inner product is at most the product of the two perpendicular residual norms, yet it must be at least \(1/9\). Consequently \(\sum_i\|b_i\|^2\ge2/9\). This condition is a positive semidefinite Schur-block inequality in the Gram matrix.

For the three surviving trees the new exact certificates also exclude every depth-one normal with squared norm at least \(99/100\). Squared norms increase along paths, so the bound applies to every nonroot. Cauchy–Schwarz then gives a uniform strict margin at the root's equilibrium. [Root gap verifier](root_gap_check.py)

The norm gap also gives an explicit separation of stable-face asymmetry from three. To see this, write \(\gamma=1/100\), let \(a_0\) be the stable-face normal and let \(r=-a_0\cdot v>1\) at an opposite vertex. Put \(t_j=a_j\cdot v\) and \(\eta=\gamma/144\). If \(t_j\ge1-\eta\) for all lateral faces, the pyramid from \(v\) to the stable face has volume fraction at least \(1-\eta\). Since the base-mixture centroid in this decomposition is \(-v/3\), its stable-face centroid \(c_0\) satisfies \(|a_j\cdot(c_0+v/3)|\le4\eta\). Here every \(a_j\cdot x\) on the solid lies in \([-3,1]\).

With \(d_j=1-a_j\cdot c_0\), the vectors \((a_j+(t_j/r)a_0)/d_j\) are a linear image of the polar of the stable face centered at its area centroid. Their hull therefore contains minus one half of each vector. Take a lateral \(a_j\) of largest norm \(m\). Clearing the positive denominators in that hull inclusion gives a point \(-c a_j-\beta a_0\) in the lateral hull, where
\[
c\ge(1-9\eta)/2,\qquad \beta\ge(1-\eta)(1+c)/3.
\]
Indeed \(d_j\) varies between \(1+1/r-5\eta\) and \(1+1/r+4\eta\), and all the lateral \(t_j\) exceed \(1-\eta\). Both \(c\) and \(\beta\) are at least \(1/2-9\eta/2\). Since the largest lateral normal must be blocked by the root, the hull point has squared norm at least \((1/2-9\eta/2)^2(3m^2+1)\). This exceeds \(m^2\) by at least \(\gamma/4-18\eta>0\), a contradiction.

Some lateral face thus has apex slack greater than \(\eta\). In covariance coordinates its polar distance to the hull of the other normals is at least \(\mu/3\). The linear physical map has operator norm at most 3 because the covariance polar contains the ball of radius \(1/3\) and the physical polar lies in the unit ball. An exposing unit direction for this separated vertex gives a point of its primal face with slack at least \(\mu/3\) in every other facet inequality. The face contains a disk of that radius. Since the whole primal solid lies in the ball of radius 3, its origin pyramid volume fraction is at least \(\mu^2/972\). The same disk center has slack at least \(\mu/3\) from the stable plane. The facet concentration bound at \(v\) gives
\[
3-r \ \ge\ (\mu^2/972)\, \eta\,(\mu/3).
\]
This is a very small uniform gap. It separates stable-face candidates from the exact pyramid case. The face-count interval is unchanged.

## Excluding well-rounded solids by spherical-cap coverage

Normalize the stable polar normal to unit length. If the polar contains the ball of radius \(b\), its vertices must cover the direction sphere by caps. A polar vertex of norm \(r\ge b\) has cap radius \(\arccos(b/r)\). A vertex of norm less than \(b\) contributes no cap, and neither do its descendants, whose norms decrease down the blocker tree. For a child of a parent with lengths \(r_c,r_p\), the angle \(\theta\) between the cap centers satisfies \(\theta\le\arccos(r_c/r_p)\) by the blocker comparison.

Bound the additional area of a child cap outside its parent. Use the common perpendicular to both centers as the latitude axis. With latitude coordinate \(t\) given by the dot product with this axis, sphere area has element \(dt\,d\phi\). Both center directions are on the equator. A cap of angular radius \(\alpha\) meets the latitude at halfwidth \(u_\alpha(t)=\arccos(\cos\alpha/\sqrt{1-t^2})\), when \(|t|\le\sin\alpha\). Parent and child halfwidths are \(u_p\ge u_c\); their centers are offset by \(\theta\). The uncovered longitude length is at most \(\min(2u_c,\max(0,\theta-u_p+u_c))\). This bound decreases with \(|t|\), because \(u_c\) decreases and differentiating the two halfwidths shows \(u_p-u_c\) increases. Each child therefore has a rigorous area bound from a finite left-endpoint sum in latitude.

The verifier divides the interval \([b,1]\) for norms into 128 cells. For a transition from a parent cell to a child cell it bounds \(\theta\) from the lower child and upper parent endpoints, and bounds the halfwidths from the corresponding radius endpoints. It uses 16 latitude cells, with rational square-root rounding and alternating cosine bounds for every angle. Dynamic programming sums the transition bounds along each branch. Coverage requires \(4\pi\) area. The root supplies \(2\pi(1-b)\), so a positive gap between \(2\pi(1+b)\) and the sum of the branch gains rules out coverage. The exact gaps are positive at \(b=1/5\) for height five, \(37/200\) for height six and \(29/200\) for height seven. If the inradius exceeds a threshold, the same ball at the threshold is available. [Spherical-cap verifier](spherical_caps_check.py)

In physical coordinates let \(\kappa=\lambda_{\max}(\Sigma)/\lambda_{\min}(\Sigma)\) be the covariance condition number. The covariance bounds give primal outer radius at most \(\sqrt{15\lambda_{\max}}\) and polar root norm at most \(\sqrt{3/(5\lambda_{\min})}\) before scaling. After normalization the polar therefore contains a ball of radius \(1/(3\sqrt\kappa)\). In particular, every eight-face candidate must have \(\kappa>25/9\), with height-specific bounds \(40000/12321\) and \(40000/7569\) for heights six and seven. This excludes a class of physical shapes across all three remaining trees.

### Highly elongated solids

Write \(\lambda_1\le\lambda_2\le\lambda_3\) for the physical covariance eigenvalues, and let \(u_0\) be the stable unit normal. Project the polar to the plane of the two lowest covariance directions. After normalizing the full root norm to one, the projected disk radius is at least \(b_*=(1/3)\sqrt{u_0^{\mathsf T}\Sigma u_0/\lambda_2}\). If \(b\) denotes the actual bound \(1/(r_0\sqrt{15\lambda_2})\), with \(r_0\) the unnormalized root norm, the removed coordinate has magnitude at most \(b\sqrt\delta\), where \(\delta=9\lambda_2/\lambda_3\). For \(\delta<1\), child and parent with full normalized radii \(r_i,r_p\ge b\) have nonzero projections. Their projected angle \(\varphi\) satisfies
\[
\cos\varphi\ge\frac{r_i^2-b^2\delta}{r_i r_p-b^2\delta}.
\]
To see this, divide each normal by its own norm and write the removed coordinates as \(t_i,t_p\). The projected cosines have numerator at least \(r_i/r_p-t_it_p>0\) and denominator at most \(1-t_it_p\). The maximum possible product of the removed coordinates is \(b^2\delta/(r_i r_p)\), which gives the displayed lower bound. It increases with \(r_i\) and decreases with \(r_p\).

The circle coverage program uses an enlarged interval of radius \(\arccos(b/r_i)\) at every projected direction. After rescaling radii by a certified lower bound for \(b\) divided by the actual \(b\), the relevant radii lie between the lower bound and one. Where the parent interval has radius \(\alpha_p\) and the child \(\alpha_i\), the additional length is at most \(\min(2\alpha_i,\max(0,\varphi-\alpha_p+\alpha_i))\). A rational radius grid bounds the path sums. In particular, for \(u_0^{\mathsf T}\Sigma u_0\ge225\lambda_2/256\), heights five, six and seven are ruled out once \(\lambda_3/\lambda_2\) is at least 45, 21 and 13, respectively. The same thresholds apply when \(\lambda_2/\lambda_1\le256/225\). The checker also includes other pairs of bounds.

An axial sign-crossing argument controls the ratio \(k=\lambda_2/\lambda_1\). Scale the polar so it contains the unit segment on the lowest-variance axis; its normal bounds are then \(x_1^2+k\|x_\perp\|^2\le9\). A blocker path from the side opposite the root starts with axis coordinate of magnitude at least one, and angular distance from that pole at most \(\arctan\sqrt{8/k}\). Just before the path crosses, its norm has grown to at least one. The crossing blocker comparison forces transverse norm greater than \(\sqrt{k}\|x\|^2/3\), so the polar angle there exceeds \(\arccos\sqrt{1-k/9}\) and \(\|x\|<3/\sqrt{k}\). In particular \(k<9\). Along at most \(h-1\) earlier edges the angular path length is at most \(\sqrt{(h-1)\log(9/k)}\) by the blocker angle bound and Cauchy–Schwarz. The exact trigonometric and logarithmic checks exclude \(k\ge42/5,17/2,171/20\) for heights five, six, and seven, respectively. [Covariance exclusion verifier](spherical_caps_check.py)

The paths from both axial extremes give stronger bounds. Normalize the two primal axial support magnitudes \(a,b\) by \(\sqrt{15\lambda_1}\). The two-sided variance bound gives \(3a^2-2ab+3b^2\le8/3\). In the polar scale above there are starting vertices with axial coordinates at least \(1/a\) and at most \(-1/b\). Fold a normal to \((x_1,\|x_\perp\|)\), preserving its norm and weakly increasing each blocker dot product. In the folded semicircle a vertex of inverse radius \(t\) at angle \(\theta\) from the positive pole must have \(t\ge\sqrt{1+(k-1)\sin^2\theta}/3\). Across a blocker edge of folded angular difference \(\varphi\), the next inverse radius is at most the previous inverse radius times \(\cos\varphi\).

The two starting vertices must reach their least common ancestor, with arm lengths bounded in some order by \((2,5)\), \((1,6)\) and \((0,7)\) for the three surviving trees. Repeating an endpoint pads a shorter arm at zero angular cost. The verifier splits the paired supports into 32 bins and propagates outward-rounded inverse radius bounds on a rational grid on the folded semicircle. At each threshold the reachable angular cells of the two arms are disjoint, even with the starts interchanged. The resulting strict bounds are \(k<5\), \(k<23/4\) and \(k<25/4\), respectively. [Two-pole path verifier](../astra_transverse/axial_paths_check.py)

The same propagation bounds the root orientation. Intersect the two propagated radius bounds at the common ancestor by taking their minimum, then propagate through the remaining common path to the root. At \(k\ge4\) this gives \(|u_0\cdot e_1|>2/5\) for height six and \(|u_0\cdot e_1|>1/2\) for height seven. At \(k\ge9/2\) the respective bounds increase to \(1/2\) and \(3/5\). [Axial root verifier](../astra_transverse/axial_root_check.py)

### Closing the projected height-seven chain

For very small removed components the order of the projected polygon is forced, even with arbitrarily small original blocker margins. Normalize the physical root to unit norm, and assume all removed coordinates are at most \(c\) in magnitude. Then normalize the projected root to norm one. The norm gap keeps all other norms less than \(999/1000\) at the cutoffs below. The projected blocker and shortcut inequalities have errors at most \(\eta=2c^2/(1-c^2)\). The factor-three inclusion persists. Applying the robust seven-face merger directly in the projected plane gives separation \(s>\epsilon/2\), since merging a closer pair incurs error at most \(\eta+\epsilon/2\). Norms therefore increase strictly along the projected chosen edges. The same deletion proof as for the physical normals gives a projected extremality gap larger than \(\Delta=\epsilon^2/32\): its upper bound on \(-x\cdot(\bar b-x)\) becomes \(\eta+\Delta\), which remains below \((\epsilon/2)(\epsilon/2-\Delta)/2\).

In height seven the only possible strict blocker of face \(i\) is face \(i-1\). In projected coordinates with \(p_i=(r,0)\), the parent has first coordinate at least \(r-\eta/r\), while every nonparent has first coordinate at most \(r+\eta/r\). If the two normals were nonadjacent, a third projected vertex would lie in their minor angular sector. It lies beyond their chord on its ray by extremality and is at distance at most \(2(\eta/r)/(r-\eta/r)\) from their segment. The inner covariance ellipse supplies a uniform lower bound on \(r\) because every projected normal is extreme. The exact constants make the displayed distance smaller than \(\Delta\), a contradiction. Hence the chain follows polygon edges and has just the closing edge between its first and last normal.

Put \(k=\lambda_2/\lambda_1\) and \(T=\operatorname{diag}(1,\sqrt k)\). If the closing edge has outward normal \(n\) forming angle \(\varphi\) with the projected root direction \(u\), its distance from zero divided by the projected root norm is \(q=\cos\varphi\). Inner ellipse containment and the root's covariance upper bound give \(3q\ge\|Tu\|\|T^{-1}n\|\). With \(c_0=(k+1)/(2\sqrt k)\) and \(d_0=(k-1)/(2\sqrt k)\), minimizing the squared product over the orientation of \(u\) reduces to minimizing
\[
c_0^2-d_0^2\cos^2\varphi-2c_0d_0s\sin\varphi+d_0^2s^2,\qquad -1\le s\le1.
\]
The product minimum is \(\cos\varphi\) when \(\sin\varphi\le d_0/c_0\), and \(c_0-d_0\sin\varphi\) otherwise. It is nonincreasing in \(k\). The checker uses this to bound the closing edge distance in two transverse regimes.

If the closing edge distance is at least \(B\), the final physical norm is at least \(B\) and the physical blocker angles sum to at most \(7\arccos(r_7^{1/7})\) by concavity of \(t\mapsto\arccos(e^{-t})\). Projection adds at most \(28c/B\), and the closing arc adds at most \(\arccos B+\arccos(B/r_7)\). One more concavity bound gives the total \(\arccos B+8\arccos(B^{1/8})+28c/B\). It is strictly smaller than \(2\pi\) for the verified constants at \(k\le29/10\) and \(\lambda_3/\lambda_2\ge45158400000000\).

A stable-face asymmetry bound \(R\) also gives \(-p_0/R\) in the projected hull. Some vertex must support that antipodal direction. If its index is \(i\) and its physical norm is \(r_i\), then for \(A\le\|p_0\|/R\) the sweep up to it plus its remaining angle to the antipode is at most \((i+1)\arccos(A^{1/(i+1)})+28c/A\), again by concavity. At \(R=33/16\), this forces \(i=7\), whose sweep is then less than \(\pi\), impossible with the closing arc less than \(\pi\). The bound applies for every allowed \(k<9\) once \(\lambda_3/\lambda_2\ge115605504000000\). With both the ellipse closing bound and \(R\le9/4\), the same calculation forces \(i\in\{6,7\}\). For each such \(i\), letting \(t=\log(1/r_i)\), \(L=\log(1/B)\), and \(f(t)=\arccos(e^{-t})\), the full sweep plus closing is at most \(i f(t/i)+(8-i) f((L-t)/(8-i))+f(L)+28c/B\). This expression increases up to \(t=iL/8\). The verifier checks \(\log(1/A)<iL/8\) and an upper bound below \(2\pi\) at \(t=\log(1/A)\). This excludes \(k\le21/5\) with \(R\le9/4\) and \(\lambda_3/\lambda_2\ge65028096000000\). [Elliptical closing verifier](ellipse_closure_check.py)

## Divergence identities determine the volume weights generically

For a cone triangle \(T\) in facet \(i\), let \(Y_T\) be its uniform area point and let \(\lambda_T\) be the volume fraction of the pyramid from the origin to \(T\). The divergence theorem and integration along rays give, for any multi-index \(\alpha\),
\[
\sum_{T\subseteq F_i,\ i} \lambda_T a_{i,j}\,\mathbb E[Y_T^\alpha]
 =\frac{\alpha_j}{|\alpha|+2}\sum_T\lambda_T\mathbb E[Y_T^{\alpha-e_j}].
\]
The right side is zero when \(\alpha_j=0\). Along a ray from the origin, the radial fraction has density \(3t^2\), which accounts for the denominator. The matrix of these identities for degrees zero through two has 30 rows and 20 columns in every simple eight-face incidence type.

I computed a rational, volume-centered realization of every type and checked that its matrix has rank 19 modulo \(2^{31}-1\). The actual volume vector is a positive null vector and is verified exactly in each example. In a fixed simple incidence type the matrix entries are rational functions of the supporting planes. A nonzero sample minor shows that the rank is generically 19, including after recentering. The rank is unchanged by an invertible linear transformation, since the identities run over all vector fields of degree at most two. Every strictly monostable realization can be perturbed within its incidence type before centering and therefore admits a perturbation with full rank.

At full rank the normalized positive weights in this system are forced to be the actual cone volumes. The moment-divergence solver option uses this determinant-free characterization alongside the exact centroid equations. A feasible solution would still need a rank check or a direct volume-centroid check, since a solver could find an exceptional configuration. The first targeted runs timed out. [Exact rank verifier](divergence_check.py)

## Exact affine-family exclusion

For fixed centroid-centered normals, an invertible affine change of the solid induces a positive definite metric on polar vectors. The blocker inequalities, root norm gap and scalar tests of the transverse energy are linear in this metric. The verifier branches over every candidate stable face and every adjacent blocker at an unstable face. A cycle contradicts strict norm increase. At every other leaf a nonnegative weighted sum of required forms is negative definite, which contradicts their nonnegative metric traces. Each interval matrix can be bounded above by its midpoint plus a diagonal correction equal to the largest absolute row sum of the interval errors. The verifier tests the resulting rational matrix by Sylvester's criterion.

The two certified boxes surround the same high-asymmetry trial shape. One has radius \(10^{-11}\) in uncentered polar coordinates and the verifier integrates the volume centroid of the solid throughout the box. The other has radius \(2\cdot10^{-6}\) in centroid-centered polar coordinates. In each box the exact vertex tests fix the incidence type and verify asymmetry greater than \(11/4\) at the relevant centroid-centered inputs. Each box has 600 checked leaves. [Affine-family verifier](metric_box_check.py)

A third box has radius \(10^{-8}\) in centroid-centered coordinates around a trial with asymmetry above 2.8578796. It uses 668 exact leaves and excludes all affine metrics there as well. [Affine-family verifier](metric_box_check.py)

A fourth box, of radius \(5\cdot10^{-7}\), surrounds a height-seven construction search result with actual asymmetry greater than \(14/5\) throughout. The same verifier excludes every affine metric in that box with 668 exact leaves. [Affine-family verifier](metric_box_check.py)

## Bounded affine coordinates from an inscribed tetrahedron

Choose a largest-volume tetrahedron among quadruples of primal vertices. Affinely send its four vertices to \(0,e_1,e_2,e_3\). Replacing one corner by any vertex multiplies the oriented volume by the corresponding barycentric coordinate. Thus every barycentric coordinate lies in \([-1,1]\) throughout the solid. In Cartesian coordinates the solid is inside \([-1,1]^3\cap\{0\le x_1+x_2+x_3\le2\}\), of volume \(23/6\), and contains the unit tetrahedron of volume \(1/6\).

For each facet write its affine slack as \(s_i(x)=h_i-n_i\cdot x\), and normalize it so the four slack values at the tetrahedron corners sum to one. Simplicity sets exactly twelve of the 32 corner slack values to zero. The eight normalization equations leave twelve free parameters for the entire shape. At the tetrahedron centroid each slack equals \(1/4\). At the solid centroid \(g\), its value \(\delta_i=s_i(g)\) is the volume average of a nonnegative slack, so \(1/92\le\delta_i\le1\). The upper bound follows by expressing the affine slack as the sum of the normalized corner values times the barycentric coordinates. Positivity lets us clear denominators in the blocker inequalities. Facet \(j\) blocks facet \(i\) precisely when \(\delta_i n_i^\mathsf{T}M n_j>\delta_j n_i^\mathsf{T}M n_i\), with \(M\) positive definite.

The generator integrates the centroid by coning every boundary triangle to the tetrahedron centroid. It verifies the vertex incidences with strict inequalities at nonincident facets. In each facet the claimed cycle edges are exposed by their second facet planes, so the labeled facets form the full surface of the convex hull. Up to incidence symmetry there are 2,578 tetrahedron choices across the fourteen simple types. The geometry equations admitted the known exact rational realization of each type, after affine transformation using its actual maximum-volume tetrahedron. The optional height constraint enforces shortest blocker path lengths and applies the absolute and depth-specific asymmetry bounds. [Tetrahedron formulation](tetrahedron_system.py)

### Shared edge coefficients

Let \(q=(1/4,1/4,1/4)\) be the chart tetrahedron's centroid. Its slack is \(1/4\) at every face. If \(u,v\) are the endpoints of an edge directed along face \(i\)'s oriented boundary and shared with face \(j\), write \(v-u=d_{ij}(n_i\times n_j)\). Using the orientation of face \(j\) reverses both vectors, so there is one coefficient for each of the 18 edges. The coefficients have the same sign. If \(x\) is the vertex used to fan-triangulate face \(i\), multilinearity and the common slack at \(q\) give the signed sixfold cone volume
\[
\det(x-q,u-q,v-q) = d_{ij}\,s_j(x)/4.
\]
The generator can use this representation for every cone volume and recover the centroid from \(q+x+u+v\) weighted by those volumes. If \(W_i\) is the signed sum of these weights over face \(i\) and \(W=\sum_i W_i\), its volume fraction about the solid's centroid is \(4\delta_i W_i/W\) and at most \(1/4\). The first full edge-based solver run timed out. An independent rational replay verifies the shared edge orientations, all 20 cone volumes and the centroid on every incidence type. [Edge moment verifier](edge_moments_check.py)

The coefficients also give the Hessian \(D\) of volume with respect to the support numbers for fixed normals. The off-diagonal entry for adjacent faces is \(|d_{ij}|\), since shifting one plane moves the shared edge in the other plane at speed \(1/\|\operatorname{proj}_{n_i^\perp}n_j\|\) per unit support displacement. Nonadjacent entries are zero. Translation invariance gives \(D N=0\) for the matrix \(N\) with rows \(n_i^{\mathsf T}\), which determines the diagonal. In the chart the support numbers relative to \(q\) are all \(1/4\), so homogeneity gives \(\nabla V=D\mathbf{1}/8\) and \(V=\mathbf{1}^{\mathsf T}D\mathbf{1}/96\). By Brunn–Minkowski, \(V^{1/3}\) is concave in the support numbers. Thus, with \(r=D\mathbf{1}\),
\[
r r^{\mathsf T}-(\mathbf{1}^{\mathsf T}r)D\succeq0.
\]
The exact replay also checks this matrix inequality and the homogeneous volume identity on all fourteen examples.

## Replay

~~~sh
python -I check_trees.py
python -B asymmetry_check.py
python -B separation_check.py
python -B root_gap_check.py
python -B reflection_check.py
python -B spherical_caps_check.py
python -B ../astra_transverse/axial_paths_check.py
python -B ../astra_transverse/axial_root_check.py
python -B ellipse_closure_check.py
python -B divergence_check.py
python -B edge_moments_check.py
python -B metric_box_check.py
python -I lift_check.py
python -B remaining_trees_check.py
python -B covariance_check.py
python -B section_covariance_check.py
python -B mixed_covariance_check.py
python -B pair_removal_check.py
python -B face_slack_check.py
python -B slack_moment_check.py
python -I lifted_gram_check.py
python -B height_six_partial_check.py
python -B lift_chambers_check.py
python -B facet_balance.py
python -I topology_reduce.py
python -B centroid_system.py 4
python -B balance_system.py 2
python -B tetrahedron_system.py --type 12 --chart 1 --height 5 --edge-volumes
~~~

The checkers and topology enumerator use the Python standard library. Approximate optimizers proposed the certificates and lifted coordinates, and the replay uses exact arithmetic. The final three commands emit SMT-LIB instances of the exact topology system, the compact facet-balance relaxation and an exact tetrahedron chart. A numerical search near the known 14-face example also tested 13-face candidates and yielded no new construction. The verifier contract requires a complete lower-bound exclusion or a smaller exact construction for a new interval submission.
