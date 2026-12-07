# Independent check of the two critical support choices in the height-seven chain

Run `python -I height_seven_crosscheck.py` to replay six integer infeasibility certificates. The main verifier in `../monostable/lifted_gram_check.py` covers the full height-seven chain by a separate argument. The six cases here correspond to root support labels 4 and 5 and a face of depth 0, 1, or 2 with centroid asymmetry exceeding 11/4. The existence of such a face follows from `../monostable/asymmetry_check.py`. The root support label satisfies the inequality $a_0\cdot (a_0+3a_j)\le 0$.

Let $X$ denote the Gram matrix of the polar normals, with $X_{00}=1$. Take $U_{k,ij}=3w_k\mathbb E_{F_k}[s_i s_j]$, using a constant slot 0 and slack slots $s_{i+1}=1-a_i\cdot y$. Here $w_k$ is the volume fraction of the facet pyramid based at $F_k$. The verifier uses the same facet-divergence identities and magnitude bounds as the main verifier. A nonnegative scalar linear combination $h(U)$ times a necessary Gram form is nonnegative. Also $h(U)X$ is positive semidefinite. These provide linear inequalities in the entries $U_{k,ij}X_{pq}$.

Two further facts apply. For every facet, nonnegativity of $(s_i-t)^2$ gives $U_{k,ii}-2tU_{k,0i}+t^2U_{k,00}\ge 0$ for $t=1,2,3$. For the high-asymmetry normal $a$, write $[-r,1]$ for the support of $a\cdot x$. The lower bound on directional variance from the reference tent in the main README gives
\[
3+5\operatorname{Var}(a\cdot x)\ge 3+(3r^2-2r+3)/8\ge 707/128.
\]
The expression is increasing for $r\ge11/4$. The left side equals $\sum_k U_{k,ii}$ for the slack slot corresponding to $a$. This supplies the conditional nonnegative scalar $128\sum U_{k,ii}-707$.

The checker identifies every integer dual row as an exact required equality, a nonnegative multiple of a required Gram inequality times a nonnegative scalar, or an integer positive semidefinite form of rank at most one times a nonnegative scalar. It sums the rows with their integer multipliers. The root coordinate equals one, and every other lifted coordinate has magnitude at most twelve. The exact residual has strictly negative upper bound in each of the six cases.
