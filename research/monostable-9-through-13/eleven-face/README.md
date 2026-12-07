# Exact eleven-facet blocker-tree exclusions

**Frozen result: 1,203 of 1,842 unordered rooted eleven-node trees excluded.** The per-height counts for heights one through six are 1, 41, 277, 509, 286 and 89. No higher tree is excluded by this checkpoint. The complete replay, including all direct and adaptive certificates, is `python -I -B run.py`. It takes only standard-library Python and compares all canonical shape strings with `excluded_shapes.json`. The encoding of a tree is an opening parenthesis, its children’s encodings sorted lexicographically, and a closing parenthesis.


For a homogeneous, nondegenerate monostable convex polyhedron with eleven facets, write its polar normals as $a_i$, using the volume centroid as the origin and normalizing every facet equation to $a_i\cdot x=1$. Choose a shortest tree of strict blockers ending at the unique stable root. Among parents on the layer one step closer to the root, choose a parent maximizing its scalar product with the child.

The centroid asymmetry bound gives $-K/3\subseteq K$ for the polar $K=\operatorname{conv}\{a_i\}$. Hence, for every index $i$ and direction $w$, there is some witness $j$ satisfying $w\cdot(a_i+3a_j)\le0$. Our first query uses $w=a_0,i=0$. Its witness $p$ must have depth at least four. In fact if its depth is $d$, the blocker inequalities bound $-a_0\cdot a_p/\|a_0\|^2$ by a product of cosines of the $d$ successive turning angles and the angle from $a_p$ to $-a_0$. If the projection is positive all these angles are acute. Their sum is at least $\pi$ by spherical triangle inequality. Concavity of log cosine gives an upper bound $\cos^{d+1}(\pi/(d+1))$, at most $1/4$ for $1\le d\le3$; the root itself cannot witness. For $d=1$ the two acute angles required are already impossible.

For the second query choose an index on the path from the root to $p$, and an integer linear combination of the normals along that path. Another witness $q$ must exist. The union of the two paths is specified entirely by $d$, their common prefix length $l$, and the number $k$ of extra edges leading to $q$. Index the first path from 0 to $d$ and assign the remaining $k$ indices in path order. The code tries all possible $p$, then looks for one second query excluding every possible $q$.

Each certificate weights homogeneous inequalities, expressed as symmetric integer matrices in the Gram matrix of these polar normals. A blocker edge contributes $a_t\cdot(a_p-a_t)\ge0$. In the shortest-tree variant a vertex at least two layers nearer the root cannot block; a vertex in the parent's layer cannot beat the chosen parent. The witness choices contribute $-w\cdot(a_i+3a_j)\ge0$. The verifier requires all weights to be nonnegative integers and proves that the negative weighted matrix is positive definite using fraction-free elimination. Its inner product with any nonzero positive semidefinite Gram matrix is positive, contradicting the inequalities. These tests work in arbitrary Gram dimension.

For a sharper two-query test, choose the first and second witnesses to minimize the corresponding directional projections. The minimizing label must satisfy each comparison with a label in the path union. It also satisfies the support bound simultaneously for every source normal in that union. The file `argmin.py` regenerates these inequalities. The joint search fits one fixed integer second direction across all witness alternatives for a given tree and then checks each certificate separately.

The third-query extension applies the same argument a second time on the union of the first two paths. It uses integer directions and source labels from that union, verifies all selected support witnesses on a possible third path, and checks each matrix exactly. Its search heuristic only limits potential coverage.

Run from this directory with Python 3.12 or later:

```sh
python -I two_arms.py
python -B verify.py
python -B adaptive.py
```

The first command verifies the universal two-arm theorem using just two integer matrices. The second enumerates unordered rooted eleven-vertex trees and reports two-query coverage. The third reports the combined coverage using both two- and three-query certificates. See [the two-arm proof](TWO_ARMS.md). Both replays use the standard library. The generator scripts use NumPy, SciPy and Clarabel 0.11.1 with SDP support. To regenerate the optional numerical searches use `python search.py`, `python search_short.py`, then `python joint.py`, `python argmin.py`, and `python adaptive.py --generate`. The certificates can be independently verified without the generator. Only certificates with strictly positive exact pivots are accepted.

The face count is held fixed at eleven. These results exclude the indicated shortest blocker-tree classes. No conclusion about monostability follows for an uncovered class, and these partial exclusions do not raise the global nine-face lower bound.
