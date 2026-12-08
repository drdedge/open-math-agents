# Minimum mass on a leaf added to eleven-face tree 1232

Suppose a homogeneous twelve-facet body has a rooted shortest-blocker tree. If deleting a nonroot leaf gives the eleven-face tree with canonical index 1232, the deleted facet contributes **strictly more than 1/2000 of the body's volume** through its pyramid with apex at the volume centroid. At least one of three retained sources assigns the leaf opposite-source weight **strictly greater than 1/500**. These inequalities give necessary conditions on a twelve-facet realization. They leave open realizations above the thresholds.

Run `python -IBS replay.py` in this directory. The checker needs only the Python standard library and the sibling eleven-face and eleven-source-witnesses directories. It reconstructs the canonical seed and verifies the 67 positive-definite integer matrices by fraction-free elimination. The compressed certificate's SHA-256 digest is in CERTIFICATE.sha256.

## Matching the tree and its sources

Label the retained eleven vertices in canonical seed order. The root is 0 and the seed parent array is [0,1,1,1,4,5,6,6,8,9]. The sources are the retained vertices with labels 0, 1 and 4 under this matching. In a given twelve-face catalog tree the numerical labels may differ. Apply the matching to the source labels before reading the conclusion. Call the omitted leaf 11 in the certificate's coordinates. Every such matching gives the bound for its source set.

Removing a leaf leaves the ancestor paths and depths of the retained vertices intact. Their normals therefore still satisfy the homogeneous seed Gram inequalities, including the chosen maximum-predecessor comparison on the preceding level. Along any physical blocker edge the parent has at least its child's norm, by the blocker inequality and Cauchy–Schwarz. Thus the omitted normal satisfies |a_11|²≤|a_0|² for every insertion site.

## The restricted twelve-normal model

Write X for the Gram matrix of the twelve normals. The only shape inequalities involving the omitted normal assert the norm bound just given. All other shape rows are copied from the eleven-label seed in the upper principal block. The argument therefore also covers any extra normal of at most the root norm with these same retained comparisons.

For each indicated source h consider a representation

    −a_h/3 = Σ_k μ_hk a_k,      Σ_k μ_hk = 1,      μ_hh = 0.

The coefficients are nonnegative and at most 10/27. The physical facet-slack construction supplies these weights. Suppose all three coefficients μ_h,11 were at most 1/500. Take the common X, the 33 blocks W_hk=μ_hk X, and their 33 complementary blocks. The complementary block is 10X−27W_hk when k belongs to the retained seed and X−500W_h,11 for the omitted label. These 67 blocks are positive semidefinite and satisfy the homogeneous shape comparisons. For each h the W_hk sum to X and the projected representation gives X_ih+3Σ_k(W_hk)_ik=0 at all twelve coordinates i. The integer certificate combines these equations and the nonnegative comparisons into a contradiction for any nonzero X. This also rules out choosing alternative capped weights separately for the three sources if all three would put at most 1/500 on the leaf.

For the physical weights specifically, μ_hk=H_k E_Fk(1−a_h·x), where H_k is the volume fraction of the centroid-to-facet pyramid. The centroidal asymmetry bound in dimension three gives −3≤a_h·x≤1 throughout the body. Therefore μ_hk≤4H_k. Applying this to the source with μ_h,11>1/500 gives H_11>1/2000. [Facet cap and centroid normalization](../twelve-centroid/facet-cap.md)
