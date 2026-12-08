# Capped projections conditioned on an interior anchor

The 90 twelve-facet and 529 thirteen-facet trees in the archive cannot occur as shortest blocker trees of a homogeneous monostable polyhedron. Each entry specifies a pivot p and an anchor c and is distinct from the earlier direct-source and pivot-tail family exclusions at this checkpoint. The proof applies to any number of facets and any Gram dimension. The tabulated cases use the canonical label order of the existing enumeration. [Canonical trees](../eleven-face/README.md) · [Previous projection families](../pivot-tail-families/README.md)

Run `python -IBS replay.py`. The verifier reconstructs each tree, checks every required angle interval using rational arithmetic, and returns the verified index sets from `verify_all()`. The catalogue records are positive certificates. [Replay transcript](REPLAY.txt)

## The projected source equation

Write r for the unit root normal. The pivot is either r itself or the unique child of r. Set s=|p| and u=p/s. If p is a root child, every nonroot normal descends from it and has norm at most s. The root's capped representation of −r/3 gives s≥1/3, so p is nonzero in both cases.

Take a nonpivot descendant c at distance h from p. Write γ for the angle between c and u and take e along the transverse component of c. If c is parallel to u, take any perpendicular unit vector. For c=0 one may set γ=0 and use any such e because every descendant of c vanishes. For a tilt α define w=−u−tan(α)e. The p-source equation requires a mean of 1/3 among the values w·aₖ/s for k≠p, with nonnegative weights at most 10/27. If the three largest upper bounds are A≥B≥C, their capped mean is at most (10A+10B+7C)/27. [Source cap](../twelve-centroid/facet-cap.md)

For b≥1, put F(b,δ)=max(0,cos(δ/b))ᵇ. Across a path of m edges from a vector x, the endpoint's projection on a unit direction at angle δ from x is at most |x|F(m+1,δ). For a positive projection multiply the blocker norm bounds and the endpoint cosine. The sum of the m+1 angles is at least δ, and concavity of log cosine bounds the product. A nonpositive projection already satisfies the upper bound. Without the endpoint projection the same argument along h edges gives |c|/s≤F(h,γ). All angles here are in degrees.

## Three bounds for a fixed inclination interval

* A descendant at distance d from p outside the subtree at c has upper projection sec(α)F(d+1,180−α).
* A descendant at distance m from c, including c itself at m=0, has upper projection sec(α)F(h,γ)F(m+1,180−|γ−α|). Indeed the angle between c and the direction of w is 180−|γ−α|. For a closed interval L≤γ≤U, replace γ in the first factor by L and replace the last angle by 180−max(|L−α|,|U−α|).
* If p is a root child, the root is the sole exterior normal. Its blocker edge implies r·u≥s. Write D for the largest distance from p. The angle between p and −r is at least 90 degrees, so every nonroot normal has projection onto −r at most s F(D+1,90). This also follows for a shorter path by padding it with zero turns. Averaging the root representation gives 1/s≤3 F(D+1,90). The exterior value w·r/s is therefore at most −1+3 tan(α)F(D+1,90).

The checker subdivides the possible inclinations from zero through min(180,90h) into closed three-degree intervals. For each interval one of its listed tilts suffices. The tilt may depend on the interval because the source representation must hold in every direction. Every individual upper bound is rounded upwards to units of 1/100000. The comparison 10A+10B+7C<9 in unscaled units then excludes the interval.

## A closed-form family with two deepest vertices

Suppose the subtree at p has height five, has exactly one vertex c at distance three and has at most two vertices at distance five. There may be arbitrarily many vertices at distance four. Take α=26°. Vertices at distance at most two have upper projection sec(26°)F(3,154°)<272/1000. The root exterior bound is also below 272/1000.

Every remaining vertex descends from c. If γ≥26°, a path to distance d≥3 from p, followed by the angle to w, must turn through a total of at least γ+(180°−γ+26°)=206°. Jensen then gives sec(26°)F(d+1,206°). For d≤4 this is less than 272/1000, and at d=5 it is less than 353/1000. If γ<26°, only the part following c is needed. It has at most two edges and its final direction is at angle at least 154° from c. The three-factor bound at 154°, padding with zero turns when necessary, again gives 272/1000. The case c=0 is immediate.

Thus the two largest bounds are at most 353/1000 and the third is at most 272/1000. Their capped mean is at most (20·353+7·272)/27000<1/3. The replay independently verifies the displayed rational comparisons and uses this closed form wherever its hypotheses hold.
