# A tilt that follows the first shared child

A homogeneous monostable polyhedron cannot have the following rooted blocker tree, in any dimension of its polar Gram representation. Choose the root as pivot p, or choose its unique child as p when it has only one child. Relative to p, suppose

1. every descendant is at distance at most five, and at most two are at distance five;
2. some child c of p lies on the path to every descendant at distance three or more from p.

The criterion covers 2,666 of the 4,766 twelve-face rooted trees and 5,620 of the 12,486 thirteen-face trees. Compared with the preceding checkpoint, **66 twelve-face and 477 thirteen-face exclusions are new**. All 66 newly excluded twelve-face shapes have height six and a unique root child. At thirteen faces, 244 new shapes have this form and 233 have height five with the root itself as pivot. All 563 ten-face and 1,238 eleven-face matches already had proofs. Applying zero-leaf deletion and sibling splitting recursively gives no further exclusions in the four face counts. The cumulative census is 673/719, 1,557/1,842, **3,438/4,766**, and **7,167/12,486**, in order of increasing face count. [New indices](new-indices.json) · [Combined replay](../CROSS-FACE-REPLAY.txt)

## Bounding a projected source

Translate to the volume centroid and normalize the root normal r to length one. Write s=|p| and u=p/s. The source at p expresses −p/3 as a convex combination of the other normals, each coefficient at most 10/27. The same assertion holds at r. Hence for every w satisfying w·p=−s, the capped weighted mean of w·aᵢ/s, omitting p, must be 1/3. [Facet cap](../twelve-centroid/facet-cap.md)

Use degrees and set F(k,δ)=max(0,cos(δ/k))ᵏ. Over a path of m blockers from a normal a, its endpoint projection in a unit direction making angle δ with a is bounded by |a|F(m+1,δ). For positive projection, multiply the m edge cosine bounds and the endpoint cosine. Their angles sum to at least δ by the spherical triangle inequality. Concavity of log cosine gives the result. For fixed δ, F(k,δ) is nondecreasing in the positive integer k, by padding the list of angles with zero. [Path and anchor bounds](../anchored-projection-families/README.md)

Let γ∈[0,90°] be the angle from u to c, and choose a perpendicular unit vector e in the direction of its transverse component. Put

    α=min(γ,26°),       w=−u−tan(α)e.

Thus w·p=−s and |w|=sec α. For γ=0 use any e perpendicular to u. If c vanishes in a weak vector realization, all its descendants vanish and one can use α=0. Actual facet normals are nonzero.

The blocker inequality gives |c|≤s cos γ. The angle from c to w is 180°−|γ−α|. For a label m edges below c, including c when m=0, its normalized projection is therefore at most

    sec(α) cos(γ) F(m+1,180°−|γ−α|).

When γ≤26°, the tilt follows c exactly, the scale factors cancel, and the bound is F(m+1,180°). When γ≥26°, the tilt stays at 26°. For a positive bound, the cosine product now contains one angle γ and m+1 angles (206°−γ)/(m+1), with total 206°. Jensen's inequality bounds it by sec(26°)F(m+2,206°). A zero product already obeys the same inequality. For m≤4 both cases give an upper bound strictly below 353/1000, and for m≤3 they give a bound below 269/1000.

Any other p-descendant is at distance at most two, and the generic path bound gives at most sec(26°)F(3,154°)<272/1000. If p is the original root, this accounts for every label contributing to its source.

## The original root as the single exterior label

If p is the unique root child, the edge condition gives r·u≥s, so the angle from u to −r is at least 90°. Every nonroot vector descends from p, allowing distance zero. Its projection on −r is at most sF(6,90°). Their root-source mean of 1/3 then implies s>0 and 1/s≤3F(6,90°). The only exterior label in the pivot source is r, whose normalized projection is bounded by

    w·r/s ≤ −1 + tan(26°)/s ≤ −1 + 3 F(6,90°)tan(26°) < 272/1000.

Thus at most two labels can contribute a value above 272/1000, and each contributes a value below 353/1000. The two exceptional labels have combined weight at most 20/27. Even granting them the full cap, the pivot-source mean is below (20·353+7·272)/27000, strictly less than 1/3. This gives the contradiction also when fewer than two exceptional labels exist.

Run `python -IBS replay.py` in this directory to check the rational cosine enclosures, the projection comparisons and the canonical tree counts. The combined `python -IB face_tree_sweep.py` verifies the newly covered indices against the earlier certified census and checks both downward reductions. [Family replay](REPLAY.txt)
