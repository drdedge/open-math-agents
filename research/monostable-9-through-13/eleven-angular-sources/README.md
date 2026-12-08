# Three sources exclude an eleven-face tree

Canonical eleven-face tree **1232** is excluded. Its parent array is [0,1,1,1,4,5,6,6,8,9]. Three sources suffice in the original capped Gram relaxation. The choice 0, 1 and 4 gives 61 positive-definite integer matrices. Every choice of at most two sources has an exact feasible witness on this tree, as verified in [the pair-source classification](../eleven-pair-classification/README.md). Thus three is the exact minimum number of source columns needed to exclude tree 1232 in this relaxation. A five-source certificate in the same model gives 101 positive-definite matrices. The angularly strengthened model below gives an independent 102-block proof. Each proof covers every possible Gram rank and every choice of the root projection minimum. The 1,546-tree checkpoint excluded other shapes, so this certificate brings unrestricted eleven-face coverage to at least 1,547 of 1,842.

Tree **517** remains open. Two additional certificates exclude labels 7 and 10 as minimizers of the root projection. Only 8 and 9 remain possible. Each conditional certificate uses sources 0 and 2 and gives 42 positive-definite matrices.

Run `python -IBS replay.py` from this directory. The standard-library checker reconstructs the canonical parent arrays with the sibling eleven-face enumerator and imports the existing eleven-label tree Gram forms and fraction-free pivot checker from eleven-source-witnesses. It rebuilds the rows and equality coefficients locally. For the smaller original-model proof, run the separate command below from the same directory. The first line verifies its SHA-256 digest. The checker reads only the compressed certificate and the sibling replay code.

    sha256sum -c ORIGINAL.sha256
    python -IBS ../eleven-source-witnesses/verify_cap.py cert-1232--1-0_1_2_4_5.json.gz

For the minimal three-source proof use the same checker with its separate archive and digest.

    sha256sum -c THREE-SOURCE.sha256
    python -IBS ../eleven-source-witnesses/verify_cap.py cert-1232--1-0_1_4.json.gz

The three-source certificate was found by grouping the five-source dual by source column. Each group contributes a linear form on the common Gram matrix while its own weighted and complementary blocks remain positive definite. Keeping three groups, rescaling them by positive integers, and choosing new nonnegative multipliers on the original Gram rows gives the smaller contradiction. The verifier checks the resulting integer weights directly.

The angular replay's one output line beginning with `whole-tree exclusion` identifies the sole new unrestricted exclusion in this package.

## Capped source weights and the angular constraint

Write a_k for the facet normals normalized by a_k·x≤1 with the uniform volume centroid at zero. Let X be their Gram matrix. Each source h has nonnegative weights μ_hk summing to one, bounded above by 10/27, with μ_hh=0 and Σ_k μ_hk a_k=−a_h/3. See the [first-moment facet cap](../twelve-centroid/facet-cap.md) for its derivation. The original five-source certificate uses the common X and, for each h and k≠h, blocks μ_hk X and (10−27μ_hk)X. Each block satisfies the standard homogeneous 11-label tree rows. The source weights sum to one and realize the opposite-vector identities. The sibling capped checker rebuilds those equalities and independently verifies this smaller archive. The strengthened model below gives a second whole-tree proof and also supplies the partial results for 517.

For depth d and nonzero a_0, write b_k=(a_0·a_k)/|a_0|². The tree edges imply b_k≥−C_d, where one may take C_d=cos(π/(d+1))^(d+1). Indeed each child's norm is at most its parent's norm times the cosine of their angle. If the final root projection is negative, append the supplement of the root-to-endpoint angle to the d consecutive edge angles. The sum of these d+1 angles is at least π by spherical triangle inequalities. All lie in [0,π/2]. Concavity of log cos gives the product bound. Zero vectors satisfy the bound directly. The rational table in mass_bounds.py uses outward upper bounds for these powers. The sibling Gram checker validates the non-elementary entries with a rational Taylor bound; the entries 1 for depths nine and ten also follow from monotone norms.

Write λ_k=μ_0k. The root barycentric equality gives Σ_k λ_k b_k=−1/3. Consequently Σ_k C_depth(k) λ_k≥1/3. Fixing λ_k to a trial value, the maximum permissible sum fills the other labels in decreasing order of C, subject to their caps. This maximum is piecewise affine in the trial value with breakpoints at the endpoints and 1−n·10/27. Exact intersections with 1/3 give closed bounds L_k≤λ_k≤U_k. The checker rounds L_k down and U_k up to multiples of 1/2700.

Every scalar times X below is positive semidefinite and satisfies the homogeneous tree and projection inequalities whenever the scalar is nonnegative. The root blocks are (λ_k−L_k)X, (U_k−λ_k)X for each of the ten nonroot labels and (Σ C_k λ_k−1/3)X. Each other source uses μ_hk X and (10−27μ_hk)X for each k≠h. Along with X itself, this gives 102 blocks for five sources. The equalities reconstruct their complementary sums, normalization and opposite-vector stationarity.

## Additional projection inequalities

Fix a nonroot i with parent p. Write I=|a_i|², P=a_i·a_p and G=a_i·a_h. Call a label k eligible when k lies outside the subtree of i and its depth is at least depth(i)−1. For every other label the excess a_i·a_k−I is nonpositive, by shortestness for earlier labels and monotone norms for descendants. The parent excess P−I is nonnegative. For every k the excess is at most |a_k|²/4 by completing the square.

Project the source-h barycentric equality onto a_i, subtract I and apply the coefficient cap to each possibly positive term. Rearrangement gives

    54G + 162I + 60(P−I)·1[h≠p] + 15 Σ_{eligible k other than p,h} |a_k|² ≥ 0.

If every label on the level of i or deeper belongs to its subtree, then P is the largest projection on a_i. This uses the maximal-parent choice among preceding-level blockers. In that case each eligible excess is at most P−I. With q equal to the smaller of 27 and ten times the count of eligible labels other than h, one further has

    P−G ≥ 0,                       9G + qP + (27−q)I ≥ 0.

These are exactly the rows in geometry.py. The integer certificate combines all block inequalities with nonnegative multipliers and the equalities with arbitrary signed multipliers. The resulting negative pairing with the nonzero physical Gram blocks contradicts positive semidefiniteness, as checked by strictly positive fraction-free pivots on each negated dual matrix.

For the conditional results only, the checker adjoins b_k≥b_j for every k and b_j≤−1/3 for the proposed minimizer j. The latter follows by averaging against λ. At depths at most three the angular bound gives b_k≥−1/4 for nonroot labels. The depth calculation for 517 leaves labels 7, 8, 9 and 10 before the two certified conditional exclusions.

## Tree 1336

A second unconditional angular certificate excludes tree 1336, with canonical parent array [0,1,1,3,3,5,6,6,8,9]. It uses the identical angular weight and projection lemmas with sources 0, 1, 2, 3 and 5. All 102 integer dual blocks are positive definite. Run `python -IBS replay_1336.py` for the separate canonical-label and certificate replay. Adding 1232 and 1336 to the 1,546-tree checkpoint gives at least 1,548 of 1,842 eleven-face trees excluded.

Tree 1336 also fails in the original capped model with only sources 0, 1 and 3. The three weighted families share X and each requires twenty positive and complementary Gram blocks, for 61 positive-definite integer dual blocks in total. The all-pair classification provides feasible witnesses for every smaller source choice, so the original-model threshold for 1336 is exactly three. Check this additional proof separately with

    sha256sum -c ORIG-1336.sha256
    python -IBS ../eleven-source-witnesses/verify_cap.py cert-1336--1-0_1_3.json.gz
