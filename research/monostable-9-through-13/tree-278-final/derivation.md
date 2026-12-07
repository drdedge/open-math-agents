# Ray and facet moment inequalities

Normalize the physical polar Gram matrix by its largest diagonal entry, so \(X_{00}=1\). A selected blocker has greater norm than its child. Thus \(|X_{ij}|\le1\). Let \(s_l(y)=1-a_l\cdot y\), \(H_k=3w_k\), \(S_{kl}=H_k\mathbb E_{F_k}[s_l]\) and \(T_{kl}=H_k\mathbb E_{F_k}[s_l^2]\), where the facet measure is uniform area. Centroid symmetry gives \(0\le s_l\le4\). The three certificates use \(l=0,1\).

For every child listed below, its parent maximizes the dot product with that child among all polar normals.

| Height | First child with the property | Last child |
| --- | --- | --- |
| 5 | 5 | 7 |
| 6 | 3 | 7 |
| 7 | 1 | 7 |

These children occupy singleton depth layers, and every deeper vertex is a descendant. The deeper vertices thus have smaller norms. Vertices above the preceding depth layer cannot block the child by shortest-path choice. Within the preceding layer, the canonical parent attains the maximum. The self-comparison also cannot beat the parent. Separately, the root maximizes the dot product with itself by its largest norm.

For a listed child take \(w=a_i\) and \(k=p(i)\), or take \(w=a_0\) and \(k=0\). Then \(D=a_k\cdot w=\max_j a_j\cdot w>0\). In particular \(v=w/D\) belongs to \(F_k\). Write \(d=s_l(v)=(D-a_l\cdot w)/D\). The complement \(4-s_l\) is also affine, has range in \([0,4]\), and takes value \((3D+a_l\cdot w)/D\) at \(v\).

Triangulate \(F_k\) by coning its boundary edges to \(v\); zero-area triangles contribute nothing. For either affine function, let \(d,b,c\in[0,4]\) be its corner values. Its first and second uniform moments in the triangle are
\[
m=(d+b+c)/3,\qquad t=(d^2+b^2+c^2+db+dc+bc)/6.
\]
Thus \(3m\ge d\), \(2t\ge dm\), and \(2t\le(d+6)m-2d\). The last inequality uses \(b^2+c^2+bc\le6(b+c)\). One also has
\[
8t+2dm-d^2-9m^2=(b-c)^2/3\ge0.
\]
For any real \(u,z\), the inequalities \(d^2\ge2ud-u^2\) and \(m^2\ge2zm-z^2\) give
\[
8t+2dm-2ud-18zm+u^2+9z^2\ge0 .
\]
Each resulting inequality is affine in \(m,t\), with common \(d\) for all triangles. Area averaging gives the same bounds for the whole facet. Multiplication by \(H_kD\) expresses every term linearly in the entries of \(H_kX,S_{kl}X,T_{kl}X\). For the complementary slack the first and second moment factors are \(4H_k-S_{kl}\) and \(16H_k-8S_{kl}+T_{kl}\). The verifier uses \(u,z\in\{0,1,2,3,4\}\).

The identity \(\sum_kT_{kl}=3+5a_l^{\mathsf T}\Sigma a_l\) follows by radial integration of the squared slack. Its range is \([10/3,6]\). For the lower endpoint, decompose the solid into pyramids with a common apex \(v_l\) at a vertex of \(F_l\). Their base-area mixture \(Y\) has \(\mathbb E Y=-v_l/3\) and \(\Sigma=(3/5)\mathbb E YY^{\mathsf T}\). Hence \(\Sigma\succeq v_l v_l^{\mathsf T}/15\). For the upper endpoint, write \(L(t)=\Pr(s_l(Y_P)\ge t)\) for a uniform interior point. Its cube root is concave by Brunn–Minkowski, and \(\int_0^\infty L(t)\,dt=1\) by centering. The support ends by \(4\), since concavity gives \(L(t)\ge(1-t/M)^3\) up to its endpoint \(M\). Moreover \((1-L(t)^{1/3})/t\) is nondecreasing there. Thus \(L(t)-(1-t/4)_+^3\) has at most one crossing from positive to negative, with equal integral. Multiplying by \(2t\) and integrating gives \(\mathbb E s_l(Y_P)^2\le8/5\), hence \(a_l^{\mathsf T}\Sigma a_l\le3/5\).

The same survival function gives the cone-volume cap. Its right derivative at zero is \(-\operatorname{area}(F_l)/(\lVert a_l\rVert V)=-3w_l\), from the volume of a thin layer at the facet. Concavity bounds \(L(t)^{1/3}\) above by its tangent \(1-w_l t\) throughout its support. Integrating \(L(t)\le(1-w_l t)_+^3\) gives \(1\le1/(4w_l)\).

Every used scalar inequality \(h\ge0\) gives both \(hX\succeq0\) and the product of \(h\) with every necessary Gram inequality. Equalities can be multiplied by any Gram entry. The lifted entries have absolute value at most twelve, using \(w_k\le1/4\) and \(0\le s_l\le4\). The integer verifier combines admissible rows and checks the positive definite matrix multipliers by fraction-free elimination. For the accumulated coefficient vector \(r\), the strict inequality \(r_0+12\sum_{i>0}|r_i|<0\) contradicts the nonnegative value of the same combination because the first variable is \(X_{00}=1\).
