# Opposite projection at the root of a short subtree

Canonical eleven-facet tree **1657** cannot be the shortest blocker tree of a homogeneous monostable polyhedron. Its parent array is [0,1,2,2,4,5,5,7,7,9]. At pivot 4, the largest three certified upper bounds for the opposite projection, divided by the squared pivot norm, are 347/1000, 8/25 and 8/25. The largest possible capped mean of these bounds is **33/100**, strictly below the required 1/3.

Run `python -IBS replay.py` in this directory. The checker regenerates the canonical parent array, verifies 143 positive-definite integer Gram blocks, and calculates the final rational bound from the tree. [Exact transcript](REPLAY.txt)

## Subtree projection criterion

Let p be any nonroot label with a nonzero normal. Assign each other label k an upper bound for −aₚ·aₖ / |aₚ|². A descendant at distance d has upper bound cos(π/(d+1))^(d+1). For a positive opposite projection, multiply the d blocker norm inequalities by the cosine of the final angle to −aₚ. The sum of the d+1 angles is at least π, and Jensen's inequality for log cosine gives the claim. A nonpositive opposite projection already satisfies the bound. The immediate parent of p has upper bound −1 by the blocker edge inequality. The one- through four-step outward bounds used here are 0, 1/8, 1/4 and 347/1000. The Gram replay checks the rational cosine estimate in its ancestor rows. [Ancestor-angle argument](../eleven-face/README.md)

The physical source row at p gives a capped convex representation of −aₚ/3 omitting p. If U₁≥U₂≥U₃ are the largest three bounds, the projected mean is at most (10U₁+10U₂+7U₃)/27 by filling the largest entries first. A result strictly below 1/3 excludes the whole tree. [Facet cap](../twelve-centroid/facet-cap.md)

## Exterior labels on tree 1657

At pivot 4 exactly one descendant, label 10, is four steps away. Every other descendant is at most three steps away. The immediate parent is 2. For each remaining exterior label x∈{0,1,3} an exact dual rules out

    X₄ₓ + (8/25)X₄₄ ≤ 0.

It follows that X₄₄>0 and the three exterior upper bounds are 8/25. The duals for x=0 and 1 use sources 0, 1 and 2. The dual for x=3 uses source 0 alone. Each certificate adds its conditional row to the ordinary unconditioned capped Gram inequalities on all its blocks. The verifier rebuilds those matrices and checks their integer pivots. [Gram dual verification](../eleven-pivot-tail/README.md)
