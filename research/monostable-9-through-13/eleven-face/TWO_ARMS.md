# A height-four blocker tree needs two separate arms

**Theorem.** In every homogeneous, nondegenerate monostable convex polyhedron, any blocker tree of height four has at least two distinct children of the root whose subtrees reach depth four. The statement is independent of face count, choice of parents, and the ambient Gram dimension once the centroid asymmetry constant three is assumed.

Suppose a child with normal $b$ contains every depth-four node in its subtree. Write $a$ for the root normal and $w=3a+b$. Since the polar hull $K$ contains $-a/3$, some normal $z$ satisfies $w\cdot(a+3z)\le0$.

If $z$ is inside the subtree of $b$, it can be reached in at most three edges from $b$. If it is outside that subtree, it can be reached in at most three edges from $a$. Pad the selected path to three edges by repeating its terminal vector. Every blocker edge with parent $u$ and child $v$ obeys $v\cdot(u-v)\ge0$, including zero for a repeated vector.

In both cases label the five vectors $0,1,2,3,4$, with $a=0$, $b=1$, and $z=4$ in this index notation. Labels $2,3,4$ are the three path steps. The two possible parent lists of the four nonroot labels are $(0,0,2,3)$ and $(0,1,2,3)$. For each list, take the negative of the weighted sum of its four edge forms $x_t\cdot(x_p-x_t)$ and the fifth form $-(3x_0+x_1)\cdot(x_0+3x_4)$. Represent each dot product by its doubled symmetric coefficient matrix. The edge weights and leading principal minors of the resulting matrix are below. Both fifth-form weights equal one.

| Three-step path begins at | Four edge weights | Five leading principal minors |
|---|---|---|
| Root | 1, 6, 10, 18 | 6, 12, 72, 240, 432 |
| Child | 5, 8, 13, 20 | 6, 44, 320, 884, 24 |

Sylvester's criterion makes both matrices positive definite. Their inner product with the Gram matrix is strictly positive since $a$ is nonzero. The nonnegative edge and support forms force this same inner product to be nonpositive. This proves the theorem. The standard-library replay is `python -I two_arms.py`.

Among the 528 unordered rooted eleven-node trees of height four, exactly 509 have only one depth-four root branch and the theorem excludes them. The remaining 19 have two such branches. These counts describe the scope of this theorem; they supply no realizations for the 19 trees.
