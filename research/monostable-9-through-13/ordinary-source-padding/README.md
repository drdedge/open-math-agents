# A feasibility barrier for ordinary capped-source exclusions

At least 285 eleven-face trees, 1,216 twelve-face trees and 4,547 thirteen-face trees admit the ordinary unconditioned capped Gram model with every source imposed simultaneously. The ten-face seeds consist of 49 independently verified feasible trees. They include all 46 physically unresolved ten-face indices at this checkpoint. The other three, 112, 113 and 324, have physical exclusions using additional conditions.

The model uses a positive semidefinite Gram matrix X with nonzero root norm. For each source h and label k distinct from h, the weighted block B(h,k) and its complement 10X−27B(h,k) are positive semidefinite. Each block, and X itself, satisfies every unconditioned tree inequality. The B(h,k) sum to X over k. For each coordinate a, stationarity reads X(a,h)+3∑ B(h,k)(a,k)=0. All inequalities are weak. The conclusions concern this model without a rank restriction, a specified root minimizer, or common facet masses.

## Appending a zero leaf

Append a leaf z to any parent, extending X and all old matrices by a zero row and column. Write M′ for that extension of M. The tree inequalities on M′ hold for every old block M. For a new leaf row the edge and comparison forms vanish. An ancestor-angle lower bound with descendant z reduces to a nonnegative multiple of the ancestor diagonal. When an old label i compares with z as a shallower label, the row reduces to M(i,i) ≥ 0. When z competes with its parent p at the preceding depth, the row reduces to M(i,p) ≥ 0, which follows from the edge row M(i,p) ≥ M(i,i). All remaining rows are unchanged.

For old sources keep the extended weights and give z the zero block. The added complement is 10X′. For the new source z assign X′/4 to the root and (3/4)B(0,k)′ to each old nonroot label k. These blocks sum to X′. In stationarity the term for z vanishes, and the weighted sum is one quarter of the old root-source stationarity expression. For the row a=z, every entry is zero.

The root complement is (13/4)X′. Each other complement is the sum (3/4)(10X−27B(0,k))′ + (5/2)X′. Every required block lies in the cone cut out by positive semidefiniteness and the tree inequalities. The original root norm persists.

## Duplicating a sibling and redistributing children

Choose a nonroot vertex and replace it by two sibling copies, distributing its children arbitrarily between them. Let π send both copies to the old vertex and each other label to its original index. For each block M take the pullback M′(a,b)=M(πa,πb). This congruence preserves positive semidefiniteness and the root norm. Depth and parent relations agree after applying π. Thus each edge and ancestor row pulls back to an old row. A shallower comparator stays shallower. A competing parent either maps to an old competitor or to the chosen parent itself, which yields equality.

For each new source h use the old source πh. For each original label k distinct from πh assign its pulled-back weighted block to one representative of k. Give every unassigned label zero weight. No selected representative maps to πh, so the omitted-self rule holds, including for each copy as source. Sums and stationarity agree with the old source after applying π to coordinate indices. Complementary blocks are old complements pulled back, or 10X′ on unused labels. The enumeration also permits adding a leaf at the root. The zero-leaf construction already covers that operation.

## Replay and scope

Run `python -IBS replay.py` in this directory. The verifier replays the 49 ten-face base witnesses and the eleven-face planar witnesses covering all eleven sources on 104 trees. For planar witnesses, scalar capped convex coefficients times X supply the weighted blocks. The verifier matches the seed parent arrays to the canonical enumeration, applies both operations to every eligible tree and deduplicates the resulting shapes at each size. At eleven faces, four of the 104 planar seeds add to the inherited coverage, giving 269. Sixteen more lifted witnesses fill every remaining eleven-face case. At twelve faces, the two padding operations produce 1,215 shapes and the existing common-mass witness for tree 2503 adds one. Padding these 1,216 shapes gives 4,547 at thirteen faces. [Sixteen additional witnesses](../eleven-all-source-completion/README.md)

The inherited matrices generally have zero or repeated rows. Their root norm is positive, so a nonzero feasible solution exists and a strictly separating dual for this ordinary model is impossible. A witness need not have distinct facet normals or yield a physical polyhedron. The eleven-face frontier incorporates the separate geometric exclusions of trees 593, 1657 and 1716. This leaves all 285 open eleven-face shapes covered by the model witnesses. The exact overlap with the checkpoint's remaining shape sets appears in [the replay transcript](REPLAY.txt).
