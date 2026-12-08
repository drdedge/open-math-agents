# Projection exclusions below a root child

Let r be the root normal, normalized to length one. Every blocker edge from parent a to child b satisfies a·b≥|b|². Consequently |b|≤|a| and b is in the closed ball with diameter [0,a]. Every source h of a physical candidate admits a scalar convex representation of −aₕ/3 by the other normals, with each coefficient at most 10/27. We use these hypotheses at the root and at one child p. The proof allows coincident normals and zero nonroot normals in any ambient dimension. [Source cap](../twelve-centroid/facet-cap.md)

## One child at the root

Set s=|p| when p is the unique root child. Every nonroot normal has length at most s. Taking norms in the root source's convex representation gives s≥1/3. In particular p is nonzero. Put u=p/s. The root edge gives r·u≥s≥1/3.

For any unit e perpendicular to u put w=−u−tan(6°)e. Then w·r≤−1/3+tan(6°)<0. The root also has negative projection in direction −u. This controls the sole exterior label irrespective of tilt azimuth. Inside the pivot subtree measure lengths in units of s. Every allowed scalar representation of −p/3 has projected mean 1/3 in either direction. The following three conditions each force a smaller mean.

* **At most two depth-four labels, no deeper label.** In direction −u a descendant at distance at most three from p has projection at most 1/4. At distance four the upper bound is cos(180°/5)⁵ < 347/1000. Giving the two deeper labels weight up to 10/27 each bounds the mean by (20·347/1000+7/4)/27 < 1/3.
* **All depth-four paths use one first edge, no deeper label.** Choose e in the direction of the common child's transverse component. If that component vanishes choose any perpendicular direction, adjoining one dimension if needed. A zero common child forces all its descendants to vanish. At distance at most three the tilted projection is at most sec(6°)cos(174°/4)⁴ < 283/1000. For a nonzero common child let γ be its angle to p. Its angle to the unit direction of w is 180°−|γ−6°|. If γ≥6°, the initial turn and the remaining turn to w have total at least 186°. Thus all projections at distance four are at most sec(6°)cos(186°/5)⁵ < 1/3. If 0≤γ<6°, retain only the three remaining edges and the endpoint projection. Their total turn is at least 174°+γ, and the initial child has norm at most s. The shorter four-factor bound sec(6°)cos(174°/4)⁴ applies. This includes γ=0.
* **One length-five tail.** Exactly two labels have distance above three, at distances four and five. Necessarily the latter is a child of the former. Tilt opposite the transverse component of the depth-four label. The exact 1,800-interval bound of the [eleven-face pivot-tail proof](../eleven-pivot-tail/README.md) shows that the maximum capped mean is less than 1/3, even allowing all the other projections to reach 283/1000. The edge ball handles the fifth step. Zero deep normals satisfy the same bound.

The path estimates used here follow by multiplying the edgewise norm bounds and the final directional cosine. If the final projection is nonpositive the stated positive upper bound holds directly. Otherwise the edge and endpoint angles belong to [0,90°), and their sum dominates the angle traversed. Concavity of log cosine gives the upper bound by equal division of that angle. Padding with zero turns covers shorter paths. A zero normal forces all subsequent normals on the path to vanish.

## Extra root leaves on twelve faces

In each tree of conditional-ids.json, p is a root child with exactly one length-five tail as above. Every nonroot label outside the pivot subtree is also a leaf child of the root. A separate rational certificate for each tree excludes 48X₀₀−100X₀ₚ≥0. The extra homogeneous row holds on every true scalar-weighted Gram and its complement whenever it holds on X. Each certificate uses just the root source and has 23 positive-definite integer blocks. In particular X₀ₚ>12/25, so p is nonzero.

Let t=r·u. The root edge gives s≤t, hence t≥√(12/25) and s>(12/25)/t. The root itself and every exterior leaf lie in the ball with diameter [0,r]. Their projections along w, divided by s, are bounded above by

    [t(sec(6°)−t)+tan(6°)t√(1−t²)] / (2·12/25).

The rational check from the eleven-face proof bounds this expression strictly below 283/1000. The same length-five tail contradiction therefore applies. The number of exterior root leaves does not enter the bound.

Run `python -IBS replay.py` in this directory. It regenerates the rooted trees, tests the three structural hypotheses, verifies the angular inequalities, and checks every conditional integer dual against its actual tree and extra row. Its `verify_all()` function returns the direct canonical index sets at each face count. The direct conclusions use true scalar source representations. A solution of the independent-block ordinary relaxation alone need not satisfy them.

Against checkpoint 8ba99c6, the three structural tests add 55 twelve-face and 322 thirteen-face exclusions. The independent projection certificates add 29 more twelve-face exclusions. The ten- and eleven-face matches already have exclusions at that checkpoint. Deletion and sibling splitting add no further open shapes at those sizes. The full new index lists are in [the checkpoint comparison](new-since-8ba99c6.json).
