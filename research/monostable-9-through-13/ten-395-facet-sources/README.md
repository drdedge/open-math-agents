# Facet-source bounds within the surviving orders on tree 395

All [30 previously surviving weak orders](../ten-395-trunk-orders/remaining.json) remain open. The additional exclusions here concern values of the physical source weights within those orders. The normalization is |a₀|=1, μ₀₈=h₈ mean₈(s₀), and h₈ is the fraction of volume in the cone from the centroid to facet 8.

| Lowest root projections | Necessary source bounds |
| --- | --- |
| 8793 | μ₀₈ > 21/100 |
| 8796 | μ₀₈ > 3/10 and mean₈(s₀) > 6/5 |
| 8937 | μ₀₈ > 1/5 and mean₈(s₀) > 147/125 |
| 8973 | μ₀₈ > 3/50 |
| 8976 | μ₀₈ > 19/100 |

The long-arm ancestors additionally satisfy E·a₄ > 4/25, E·a₅ > 12/25 and z₅ > −12/625 in every order. [Two-tree ancestor proof](../ten-349-root-orders/README.md)

Applying the [subset-mass bound](../ten-edge-covariance/SUBSET-MASSES.md) to facet 8 alone yields lower bounds on its physical cone-volume fraction h₈. In the table order these are 61/1000, 47/500, 57/1000, 7/500 and 27/500, all strict. Interchanging the sibling leaves 8 and 9 gives the mirrored bounds. Run `python -IBS replay.py`. [Replay transcript](REPLAY.txt)

## A planar source at the root-opposite contact

Let x be any known point of a physical facet F, let mⱼ be the mean of sⱼ over F, and write tⱼ=sⱼ(x)/mⱼ for j≠F. For source k the [planar source identity](../pyramidal/PLANAR-ATOM.md) gives

    3 − tₖ = 2 Σⱼ γⱼ tⱼ,    Σⱼ γⱼ=1,    γₖ=0,    γⱼ≤4−2√3.

Indeed tⱼ=1−pⱼ·(x−c_F), and Σγⱼpⱼ=−pₖ/2. The same identity holds for the source 4−sₖ after normalization, using the opposite gradient and its own edge weights. For every j, the polygon centroid bound for the nonnegative affine function 4−sⱼ gives mⱼ≤(8+sⱼ(x))/3. Thus tⱼ≥3sⱼ(x)/(8+sⱼ(x)), an increasing function of the contact slack. The two smallest such lower bounds on potential neighbors other than F and k give a valid lower bound for the weighted average, with at most 4−2√3 on the smaller one. This uses the ordering alone and permits ties.

For prefix 8937, put y=−z₈ and x=−u/y. This point belongs to facet 8 since 8 is a minimum of the root projection. Each index other than 8 and 9 has zⱼ≥z₃≥−1/4. The capped opposite-root average implies 20y+7/4≥9, and the depth-five path bound gives y≤27/64. Hence 29/80≤y≤27/64. Every nonleaf j has contact slack at least d=1−1/(4y). For source k=0, only label 9 can have a smaller contact value than 3d/(8+d). Using the rational upper bound 67/125 on the atom cap gives

    mean₈(s₀) ≥ (1+1/y) / [3 − 2(1−67/125)·3d/(8+d)] > 147/125.

The final strict bound follows by rational interval arithmetic. [Contact checker](contact.py)

## Source mass and mean certificates

Start with the [tilted mass and root-source model](../ten-395-tilted-orders/README.md). To disprove μ₀₈≤b, append the Gram matrix X weighted by b−μ₀₈. To disprove mean₈(s₀)≤b, use the weight b h₈−μ₀₈. Multiply the original shape constraints by this same weight, as is valid throughout the branch being excluded. The weighted matrices include E, the horizontal direction of a₇. Impose −z₇≥1/6, E·a₆≥1/3, E·a₇≥3/20 and −E·a₃≥2/35 on each nonnegative weight. [Verified trunk and support bounds](../ten-395-trunk-orders/README.md)

For prefix 8796 also impose −z₇≥159/500 and E·a₆−E·a₇≥k(z₆−z₇), where k=−cot(4 arctan(13/20)). The latter follows from a₆·a₇≥|a₇|² after resolving a₇ along u and E. Here z₆≥z₇ and q>13/20, so −cot θ≥k. The checker reconstructs these models and verifies the integer duals. [Source-bound checker](source_bounds.py)

## A separation from global subset-mass bounds

Start with the centered ten-face prism |x|,|y|,|z|≤1 and |x+y|,|x−y|≤19/10. Hold the cone masses fixed and move both x-side facet centroids up by 1/20 and both y-side facet centroids down by 1/20. The altered assignment satisfies the global rank-four mass-flow equations, all [subset-mass inequalities](../ten-edge-covariance/SUBSET-MASSES.md), the pairwise and triple overlap bounds (minimum overlaps 380/597 and 454/995), all directional row-covariance inequalities, and the polygon vertex bounds for each slack sₖ and its complement 4−sₖ.

The geometric common-row condition also excludes this assignment. For sources 0 and 8 take d=(1,0,1), so a₀·d=a₈·d=1. Any componentwise common row c dominated by both source rows satisfies −Σ cⱼ aⱼ·d ≤ Σ min(M₀ⱼ,M₈ⱼ) max(−aⱼ·d,0)=65/199. The negative barycenter projection required by the common row is 1/3 for every convex combination of the two sources.

On the facet x=1 consider the top source z=1. Only the bottom facet z=−1 has a negative vertical projected normal. The altered centroid height δ=1/20 therefore forces the bottom atom to equal (1+δ)/(2(1−δ))=21/38, greater than 4−2√3. Without the atom cap the remaining weight splits equally between the two lateral neighbors. The altered assignment illustrates the additional restriction imposed by the local cap, while the actual prism has its original facet centroids. [Exact prism check](prism.py)

A second prism with |x+y|,|x−y|≤3/2 and the same centroid shifts separates the local cap even after imposing every geometric common row. The verifier checks explicit rational assignments to all 45 pairs and 120 triples. Each common row is nonnegative, dominated componentwise by every selected source, has total at least 1/3 for a pair or 1/9 for a triple, and has the required barycenter. Each pair mixing coefficient lies in [27/64,37/64]. The same scalar subset, covariance and vertex checks pass. The forced bottom atom on x=1 is still 21/38 because the vertical source normals are unchanged. [Rational common rows](common-witnesses.gz)
