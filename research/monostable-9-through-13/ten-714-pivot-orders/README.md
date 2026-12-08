# Two necessary pivot projection orders on ten-face tree 714

For the pivot p=a₄ let Xᵢⱼ=aᵢ·aⱼ, let gᵢ=−X₄ᵢ for i∈{0,1,2}, and set U=X₄₄/4. Every physical realization of the tree must obey one of the following two orders, with ties allowed.

| Order | Descending order | Necessary source bound |
|---|---|---|
| 1 | g₀, g₁, U, g₂ | 10g₀+10g₁+7U ≥ 9X₄₄ |
| 4 | g₀, U, g₁, g₂ | 10g₀+17U ≥ 9X₄₄ |

Both remaining cases in particular have g₀≥29X₄₄/80. Case 4 requires g₀≥19X₄₄/40. These bounds concern all coordinates of the named tree. Whole-tree exclusion remains open.

## A lower bound on two facet masses

Normalize the root to unit length and set s=|p|. In the root's opposite-source equation the nonroot labels before p have opposite projection at most 1/4 by their depths. Every other label has norm at most s. Thus s≥1/3. Since all normals have norm at most one, every projection on −p is at most s≤3s². The two orders show that only labels 0 and 1 can exceed U=s²/4. If their combined coefficient in the pivot's source column is m, the projected mean is bounded above by s²(3m+(1−m)/4). To attain s²/3 requires m≥1/33. In order 4 the same bound applies to label 0 alone.

Writing Hᵢ for the fraction of volume in the centroid cone over facet i, the physical inequality μ₄ᵢ≤4Hᵢ therefore gives H₀+H₁≥1/132. Order 4 gives H₀≥1/132. [Cone mass and source relation](../ten-physical-roots/README.md)

## Projection and exact classification

The parent array is [0,1,2,3,4,5,6,5,8]. All normals descended from 4 are at most three edges away and have projection on −p at most U by the cosine-product bound. Its parent 3 satisfies −X₄₃≤−X₄₄. Also p is nonzero. Otherwise all its descendants vanish, while all remaining labels lie at distance at most three from the root and have opposite-root projection at most one quarter of the squared root norm. This contradicts the root's opposite-source equation.

Project the scalar capped representation of −p/3 on −p. Replacing all projections other than g₀,g₁,g₂ by U can only increase their weighted sum. The three largest entries of the resulting list have possible weights 10/27, 10/27 and 7/27 at a maximizing vertex of the capped simplex. We may use three virtual copies of U, as there are six eligible labels outside {0,1,2}. This gives four order inequalities per case, including the capped-mean lower bound. Each added inequality is homogeneous in X and holds on the true nonnegative scalar multiples of X.

The 24 weak orderings of g₀,g₁,g₂,U cover all choices including ties. Six orderings start with U and cannot attain X₄₄/3. Ordinary capped sources {0,1,4} yield exact exclusions for fifteen more orderings, with 55 positive-definite dual blocks in each. All three remaining orderings have integer positive-definite lifted primals for those same sources and rows. These verify feasibility of the specified block relaxation.

The third lifted-primal case has g₁≥g₀≥U≥g₂ (order 7). A true root representation requires some root-projection minimizing label j with X₀ⱼ≤−X₀₀/3. Depths zero through three cannot attain that value. The subtree swap exchanging 6 with 8 and 7 with 9 fixes 0,1,2,4. Thus j=4,5,6,7 covers all candidate minimizers up to symmetry. Four exact 55-block duals exclude order 7 after adding the appropriate minimizer rows. This step uses scalar validity of each branch condition and leaves exactly the two necessary orders shown in the table.

Run `python -IBS replay.py` in this directory. The checker re-enumerates the tree, reconstructs every projection and source row, and verifies all 19 integer duals and all three integer block primals. The order identifier is its zero-based index in Python's permutations of (0,1,2,−1), where −1 denotes U.
