# Exact eleven-facet blocker-tree exclusions

For a homogeneous, nondegenerate monostable convex polyhedron with eleven facets, write its polar normals as $a_i$, using the volume centroid as the origin and normalizing every facet equation to $a_i\cdot x=1$. Choose a shortest tree of strict blockers ending at the unique stable root. Among parents on the layer one step closer to the root, choose a parent maximizing its scalar product with the child.

The centroid asymmetry bound gives $-K/3\subseteq K$ for the polar $K=\operatorname{conv}\{a_i\}$. Hence, for every index $i$ and direction $w$, there is some witness $j$ satisfying $w\cdot(a_i+3a_j)\le0$. Our first query uses $w=a_0,i=0$. Its witness $p$ must have depth at least four. In fact if its depth is $d$, the blocker inequalities bound $-a_0\cdot a_p/\|a_0\|^2$ by a product of cosines of the $d$ successive turning angles and the angle from $a_p$ to $-a_0$. If the projection is positive all these angles are acute. Their sum is at least $\pi$ by spherical triangle inequality. Concavity of log cosine gives an upper bound $\cos^{d+1}(\pi/(d+1))$, at most $1/4$ for $1\le d\le3$; the root itself cannot witness. For $d=1$ the two acute angles required are already impossible.

For the second query choose an index on the path from the root to $p$, and an integer linear combination of the normals along that path. Another witness $q$ must exist. The union of the two paths is specified entirely by $d$, their common prefix length $l$, and the number $k$ of extra edges leading to $q$. Index the first path from 0 to $d$ and assign the remaining $k$ indices in path order. The code tries all possible $p$, then looks for one second query excluding every possible $q$.

Each certificate weights homogeneous inequalities, expressed as symmetric integer matrices in the Gram matrix of these polar normals. A blocker edge contributes $a_t\cdot(a_p-a_t)\ge0$. In the shortest-tree variant a vertex at least two layers nearer the root cannot block; a vertex in the parent's layer cannot beat the chosen parent. The witness choices contribute $-w\cdot(a_i+3a_j)\ge0$. The verifier requires all weights to be nonnegative integers and proves that the negative weighted matrix is positive definite using fraction-free elimination. Its inner product with any nonzero positive semidefinite Gram matrix is positive, contradicting the inequalities. These tests work in arbitrary Gram dimension.

The third-query extension applies the same argument a second time on the union of the first two paths. It uses integer directions and source labels from that union, verifies all selected support witnesses on a possible third path, and checks each matrix exactly. Its search heuristic only limits potential coverage.

Run from this directory with Python 3.12 or later:

```sh
python -B verify.py
python -B adaptive.py
```

The first command enumerates unordered rooted eleven-vertex trees and reports complete two-query coverage. The second command reports coverage including third queries at heights up to five. Both replays use the standard library. The generator scripts use NumPy, SciPy and Clarabel 0.11.1 with SDP support. To regenerate the optional numerical searches use `python search.py`, `python search_short.py`, then `python adaptive.py --generate`. The certificates can be independently verified without the generator. Only certificates with strictly positive exact pivots are accepted.

The face count is held fixed at eleven. These results exclude the indicated shortest blocker-tree classes. No conclusion about monostability follows for an uncovered class, and these partial exclusions do not raise the global nine-face lower bound.
