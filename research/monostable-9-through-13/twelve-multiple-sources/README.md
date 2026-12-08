# Unrestricted twelve-face capped source exclusions

Each certificate excludes an entire rooted shortest-blocker tree for every Gram rank. The source columns share a common Gram matrix X. Each source h represents −a_h/3 with coefficients of sum one, vanishing on h and bounded between zero and 10/27. For each allowed coefficient the lift uses a weighted matrix and a complementary matrix. Together with X, two-source proofs have 45 blocks and three-source proofs have 67. These are the ordinary weak capped source conditions. [Facet cap derivation](../twelve-centroid/facet-cap.md)

Run `python -IBS replay.py` from this directory. The standard-library replay rebuilds the 4,766 rooted-tree enumeration and checks the parent array stored in each certificate. For every dual it uses fraction-free integer pivots to establish strict positive definiteness of every matrix. Each line beginning with `whole-tree exclusion` gives the canonical index and parent array.

The original seven certificates cover the following trees. Trees 213 and 252 use sources {0,4}, and tree 3440 uses {0,3}. Tree 3035 uses sources {0,1,5}. Trees 3139 and 3195 use {0,1,4}, and tree 3457 uses {0,1,3}.

The triples on trees 3139 and 3195 are inclusion-minimal. For each tree, every pair within {0,1,4} admits a strictly positive-definite rational lifted primal, checked against all tree inequalities. Each pair can have its own common Gram matrix. The three-source dual excludes a common solution for all three labels.

## Five further whole-tree exclusions and a complete prefix family

The ordinary sources {0,1,5} exclude five further trees, 3026, 3027, 3032, 3033 and 3034. Each top-level certificate proves infeasibility for every Gram rank. Applying deletion and sibling padding to these five adds no eleven- or ten-face shapes to the preceding checkpoint.

Among all 4,766 canonical twelve-face trees, exactly twelve start with the parent sequence [0,1,1,1,1,5,6,7]. For the fixed triple {0,1,5}, the duals exclude 3018 and 3028 through 3035. Strict rational primals establish feasibility on 3036 through 3038. Thus changing only the parent of label 11 from 8 to 10 takes the excluded tree 3035 to the feasible tree 3036. These primals concern the lifted necessary conditions. They do not establish realizability in three dimensions or the existence of a monostable solid.

The triple is inclusion-minimal on both 3033 and 3035. On 3026, 3032 and 3034 either pair {0,1} or {0,5} suffices for exclusion, while {1,5} admits a rational primal. An additional pair dual excludes 3457 with just {0,3}. Moving label 11 from parent 8 to parent 10 yields tree 3458 and a strict rational primal for the same pair. The supplementary receipts are in the prefix subdirectory. The main replay verifies each and regenerates the canonical family.
