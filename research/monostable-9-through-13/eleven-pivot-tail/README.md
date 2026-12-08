# A six-degree projection at an interior vertex excludes trees 593 and 1716

Canonical eleven-facet trees **593** and **1716** cannot occur as the shortest blocker tree of a uniform monostable polyhedron. Their parent arrays are [0,0,2,3,4,2,6,7,8,9] and [0,1,2,3,4,2,6,7,8,9]. Both have the same subtree at vertex 2. The conditional Gram certificates control the two normals outside that subtree. A tilted projection then contradicts the actual opposite-source equation at vertex 2. The proof applies in every Gram dimension.

Run `python -IBS replay.py` in this directory. The standard-library checker regenerates the two canonical trees, rebuilds the lifted equalities and homogeneous Gram rows, checks every integer multiplier and verifies positive definiteness by fraction-free pivots. The same command verifies all 1,800 rational inclination intervals for the angular estimate. [Replay transcript](REPLAY.txt)

## The common subtree

Normalize the root r=a₀ to unit length. Write p=a₂ and s=|p|. In each tree the descendants of 2 consist of a three-edge arm 2–3–4–5 and a five-edge arm 2–6–7–8–9–10. Only labels 9 and 10 are more than three edges from p. The certificates below ensure s>0. Work in units of s inside this subtree. Put u=p/s, take e perpendicular to u in the direction of the transverse component of a₉, and set w=−u−tan(6°)e. If that component vanishes take any perpendicular unit vector, adjoining a dimension if necessary.

Since −p/3 has a capped representation by the other normals, its projection onto w, divided by s, must be 1/3. We show that every such projected mean is strictly smaller. The argument adapts the nine-face depth-five tail estimate to an interior vertex, two exterior normals and the cap 10/27. [Earlier tilted-tail lemma](../nine-weighted/shape205.md) · [Physical source cap](../twelve-centroid/facet-cap.md)

Every descendant at distance at most three has projection w·aₖ/s at most sec(6°)cos((180°−6°)/4)⁴ < S=283/1000. This follows from the triangle inequality for angles and concavity of log cosine on the blocker path. The next section bounds the two exterior projections by S as well.

Write β for the angle of a₉ with p, n=|a₉|/s, F=−cosβ−tan(6°)sinβ and T=sec(6°). Then w·a₉/s=nF and w·a₁₀/s≤n(F+T)/2 by the blocker ball at a₉. Four blocker steps give n≤cos(β/4)⁴. The inequalities also hold if a₉=0, when its child is zero. On each inclination interval the checker finds upper bounds U for either deep projection and V for their sum, accounting for the sign of each coefficient of n. With both deep weights bounded by 10/27, the mean is at most the maximum of S, (10U+17S)/27 and (10V+7S)/27. These three bounds correspond to zero, one or two deep projections above S. Every interval gives a strict bound below 1/3.

## The exterior labels for 593

The extra Gram row represents 48X₀₀−100X₀₂≥0. Under this hypothesis the root-source dual has 21 positive-definite integer blocks. Thus X₀₂>12/25 when X₀₀=1. Put t=r·u. The root-to-pivot edge gives s≤t, hence st>12/25, t≥√(12/25) and s>(12/25)/t.

Along w the root has projection at most −t+tan(6°)√(1−t²). The remaining exterior label 1 lies in the ball with diameter [0,r], so its projection is at most (T+w·r)/2. This latter quantity also bounds the root projection since w·r≤T. Dividing by s bounds both exterior values by

    [t(T−t)+tan(6°)t√(1−t²)] / (2·12/25).

Here t(T−t) decreases for t≥6928/10000, and t√(1−t²)≤1/2. Substitution gives a rational outward upper bound strictly below S.

## The exterior labels for 1716

For each x∈{0,1} the dual certificate excludes

    X₂ₓ + (9/40)X₂₂ − (11/200)Xₓₓ ≤ 0.

The x=0 certificate has 61 blocks and uses sources 0, 1 and 2. The x=1 certificate has 21 blocks and uses source 0. In particular p cannot be zero. Put z=|aₓ|/s. Cauchy–Schwarz and tan(6°)<11/100 give

    w·aₓ/s ≤ −X₂ₓ/X₂₂ + tan(6°)z
            < 9/40 − (11/200)z² + (11/200)(1+z²)
            = 7/25 < S.

All three certificates use the ordinary capped Gram matrices for the listed sources, with the displayed conditional row added to each block. Their contradictions arise by pairing the dual with X and its nonnegative scalar multiples μₕₖX and (10−27μₕₖ)X. The final angular argument needs the genuine scalar source representation at vertex 2.
