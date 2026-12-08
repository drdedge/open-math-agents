# Root projection orders on tree 431

Normalize the longest polar normal to |a₀|=1 and put xᵢ=a₀·aᵢ. On the two arms 0–1–2–3–4 and 0–5–6–7–{8,9}, every edge strictly decreases x. In any order of increasing x, the three smallest labels are 4, 8 and 9, followed by 3 and 7 in either order. Also x₁>x₆. These restrictions leave 60 full orders, or 30 up to exchanging 8 and 9. Five exact Gram certificates, one physical facet-mass certificate and terminal sibling symmetry reduce these to **48 full orders**, or **24** up to symmetry. Every node at a deeper level has strictly smaller root projection than every node at a shallower level. This follows even in the presence of ties, since any ordering consistent with ties must pass the exclusions. The tree remains open.

## A path bound counting only decreasing edges

For a chain from a₀ to a normal with root projection x, let k count the edges across which the root projection strictly decreases. Then

    max(0,−x) ≤ max(0,cos(π/(k+1)))^(k+1).

To see this, a vector of length n at angle α to a₀ has potential Vₘ(n,α)=n max(0,cos((π−α)/m))ᵐ for m≥1. In particular V₁ is its negative projection clipped at zero. If an edge goes from (n,α) to (n',β), the blocker inequality and spherical triangle inequality imply n'≤n cos|β−α| and |β−α|<π/2. For any edge, Vₘ(n',β)≤Vₘ₊₁(n,α). For a positive left side, apply concavity of log cos to the one angle |β−α| and m copies of (π−β)/m. Their sum is at least π−α. The zero case follows from nonnegativity.

An edge with n'cosβ≥n cosα also obeys Vₘ(n',β)≤Vₘ(n,α). For β≤α this follows from n'≤n and monotonicity in the angle. For β>α the hypothesis forces cosα<0: if cosα≥0, the strictly smaller cosβ together with n'≤n makes the inequality impossible. Put φ=π−β<π−α<π/2. The ratio cos(φ/m)ᵐ/cosφ is nondecreasing in φ, since its logarithmic derivative is tanφ−tan(φ/m)≥0. Multiplying that comparison by n'(−cosβ)≤n(−cosα) proves the claim. Working backwards from V₁ at the endpoint increments m only on strictly decreasing edges. At the root n=1 and α=0, giving the stated bound.

For paths with at most three decreasing edges the endpoint bound is at most 1/4. With four it is below 347/1000. The capped opposite-root identity represents −a₀/3 using weights at most 10/27, so the three largest negative projections, weighted by 10, 10 and 7, have sum at least 9. Two entries below 347/1000 and one at most 1/4 cannot achieve that sum. Hence all three depth-four endpoints must have strictly more than 1/4 negative projection, and all four edges on every endpoint path strictly decrease x. All shallower nodes have negative projection at most 1/4. [Capped root representation](../ten-physical-roots/README.md)

## Comparisons across the arms

At depth d∈{1,2,3} on a four-edge path, fix an intermediate normal of length n and angle α. The ordinary path bound from the root gives n≤max(0,cos(α/d))ᵈ. The endpoint negative projection is at most n max(0,cos((π−α)/(5−d)))^(5−d). These estimates follow by the same log-cos argument, counting all edges.

For an alleged comparison xᵢ≤xⱼ across the arms, place xᵢ in a projection bin t. Bound the endpoint of the first arm and the two endpoints of the second by U and V respectively. For the node on the lower side of the comparison use all cells whose root projection can be no greater than the upper end of bin t. For the node on the upper side use all cells whose root projection can be no smaller than the lower end. The root weight cap gives the necessary inequality max(10U+17V,7U+20V)≥9. The replay exhibits the five comparisons for which every bin violates it.

Angles are partitioned into 1/32-degree cells, norm and projection widths are 1/4000, and the checker carries outward integer bounds in millionths. The lower endpoint of each cell determines the upper norm, and the upper endpoint determines the remaining-path cosine. Projection bounds include all products of the two signed cosine endpoints and the two norm endpoints. Closed bins at a common endpoint are covered by using the floor of each projection multiplied by the grid size throughout. A norm of zero cannot be a facet normal.

Run `python -IB replay.py` with Python 3 and a C++17 compiler. It regenerates the rational cosine enclosures, checks all cross-arm divisions and enumerates the remaining orders. The five small integer duals combine ranked Gram rows with nonnegative coefficients into a negative definite matrix, tested by exact elimination. The remaining inversion of depth one and depth two has canonical order 8947365210. The [physical model](../ten-physical-roots/README.md) with source slacks 0 and 4 excludes that order via an exact integer dual, including the shared-mass and lower-set edge inequalities. [Replay](REPLAY.txt)
