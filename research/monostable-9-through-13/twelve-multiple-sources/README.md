# Unrestricted twelve-face capped source exclusions

Each certificate excludes an entire rooted shortest-blocker tree for every Gram rank. The source columns share a common Gram matrix X. Each source h represents −a_h/3 with coefficients of sum one, vanishing on h and bounded between zero and 10/27. For each allowed coefficient the lift uses a weighted matrix and a complementary matrix. Together with X, two-source proofs have 45 blocks and three-source proofs have 67. These are the ordinary weak capped source conditions. [Facet cap derivation](../twelve-centroid/facet-cap.md)

Run `python -IBS replay.py` from this directory. The standard-library replay rebuilds the 4,766 rooted-tree enumeration and checks the parent array stored in each certificate. For every dual it uses fraction-free integer pivots to establish strict positive definiteness of every matrix. Each line beginning with `whole-tree exclusion` gives the canonical index and parent array.

The archive covers seven trees. Trees 213 and 252 use sources {0,4}, and tree 3440 uses {0,3}. Tree 3035 uses sources {0,1,5}. Trees 3139 and 3195 use {0,1,4}, and tree 3457 uses {0,1,3}.

The triples on trees 3139 and 3195 are inclusion-minimal. For each tree, every pair within {0,1,4} admits a strictly positive-definite rational lifted primal, checked against all tree inequalities. Each pair can have its own common Gram matrix. The three-source dual excludes a common solution for all three labels.
