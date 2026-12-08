# An affine-regular eleven-gon cannot give a monostable homothetic frustum

A proper homogeneous frustum over any affine image of a regular eleven-gon has at least two strictly stable facets. Its two caps can have any positive scale ratio, translation and separation. This covers every invertible affine image of the entire solid. Equal cap sizes are [oblique prisms](../oblique-prisms/THEOREM.md); below the scale ratio is 0<k<1.

Use the [centroid and polar coordinates](README.md): large cap −bc, small cap tc, lateral vertices aᵢ=c+uᵢ=(wᵢ,h), with c=(s,h), h>0, b≥3, 1<t<b. Let S=|s| and R=max |wᵢ|. The polygon with vertices uᵢ is a linear image of a regular eleven-gon, since the centered cap polar and the projection isomorphism have this property. Indices are cyclic. For γ=cos(π/11), the midpoint of uᵢ₊₅ and uᵢ₊₆ is −γuᵢ. In particular −g uᵢ lies in the lateral polygon centered at zero for g=191/200<γ. When taking a scalar projection, keep the exact midpoint first, then use γ≥g with the sign indicated below.

**Paths to a common stable facet.** A weak blocker a' of a satisfies a·a'≥|a|². Distinct vertices give |a'|>|a|. A nonstrict facet admits an edge-neighbor blocker because its edge halfplanes cut out the facet. Fix one such successor for each nonstrict facet. If there is only one strict facet, two successor paths terminate there. Stop the paths at their first common vertex M, possibly a starting vertex. Their prefixes are disjoint except for M. The union of these prefixes is a simple path between the starting vertices.

For each full-dimensional blocking step its angle θ is acute or zero and |a|/|a'|≤cos θ. Between two lateral vertices the same holds for nonzero planar components because the common height h cancels. On a simple path with one or two runs of increasing norms towards M, multiplying gives the product of the starting norms divided by |M|² at most the product of the cosines. Angular distance satisfies the triangle inequality regardless of orientation. When angles sum to at least π and there are at most j of them, padding with zeros and concavity of log cos bounds that product by Cⱼ=cos(π/j)ʲ.

**A cap cannot be the sole stable facet.** When the large cap is nonstrict a lateral blocker exceeds both caps in full norm, and any largest lateral is strictly stable. If both caps are strict there is nothing to prove. In the remaining case the large cap is strict, and a small-cap blocker forces every largest lateral a to have |a|>t|c|. Suppose first k≤3/5, which gives b≤5. If −bc weakly blocked a=c+u, then |u|<(b+1)|c|≤6|c|. Maximality gives |c−gu|≤|c+u|, hence c·u≥−(1−g)|u|²/2>−|c|². This gives c·a>0, incompatible with blocking by −bc. Thus a is a second stable facet. If k≥3/5 and the large cap were the only strict facet, the path from the antipodal small cap would give t/b≤C₁₂ using at most 12 edges. In fact t/b=(1+2k+3k²)/(3+2k+k²) increases with k and already exceeds 7/10 at 3/5, whereas C₁₂<7/10.

**The large cap is nonstrict.** Choose a greatest lateral w=Rd and a lateral X blocking the large cap. From −s·X≥bS²+(b+1)h² one has S>0. Write e=s/S and L=|c|/S≥1. Set P=−X·e. Then P/S≥(b+1)L²−1≥b. From the nearly opposite pair to X choose Y with maximal e coordinate among the two and put Q=Y·e. Their midpoint has e coordinate S+γ(S+P), hence

    Q/S ≥ 1+g(b+1)L²,       R≥Q.

The nearly opposite pair to w has midpoint (1+γ)s−γw. One of the pair, Z, satisfies

    −Z·d ≥ γR−(1+γ)S ≥ gR−(1+g)S.

Assume a unique strictly stable facet, necessarily the largest lateral. If the last lower bound exceeds b|c|, Z and every successor have full norm exceeding both caps. They must stay on the lateral cycle. The simple path from Z to w has five or six edges. The angle from −d to Z and the blocking angles sum to at least π. Consequently (−Z·d)/R≤C₇. But R/S≥1+4g above gives (−Z·d)/R≥g−(1+g)/(1+4g)>C₇. It suffices to consider the residual bound

    R/S ≤ (bL+1+g)/g.

**Two nearly opposite lateral starts for b≤25.** X exceeds both caps in full norm since X blocks the larger cap (here X denotes its planar component). Y also exceeds both: Q/S≥1+g(b+1)L²>bL, since g(1+b)>b−1 for b≤25 and the difference increases for L≥1. Their paths to the unique stable vertex cannot visit either cap. The simple path through their first meeting M is one of the two arcs between their indices. Its length is five or six. Include the acute endpoint angles from −e to X and from Y to e: the total of these angles and all planar blocking angles is at least π. The cosine product bound now gives

    PQ/R² ≤ PQ/|M_planar|² ≤ C₈.

On the other hand the estimates for P, Q and R yield

    PQ/R² ≥ b g² [1+g(b+1)L²]/(bL+1+g)²
          ≥ 3g²(1+4g)/(4+g)² > C₈.

For the second inequality the derivative with respect to L has the sign of g(b+1)(1+g)L−b, which is positive. At L=1 the derivative with respect to b has the sign of (2g−1)b+1+g, again positive.

**Two antipodal cap starts for b≥25.** The prefixes from the two caps meet at some full normal M; the union has at most 12 edges on 13 vertices. Their endpoint directions are exactly opposite. Multiplication along the two prefixes yields

    bt|c|²/(R²+h²) ≤ bt|c|²/|M|² ≤ C₁₂.

The largest full norm is the greatest lateral norm since X blocks the large cap. Direct substitution gives

    2−b+t = 4k(k²+4k+1)/[(k²+2k+3)(3k²+2k+1)] ≥ 0.

Using h≤|c| and the residual bound divided by |c| therefore gives

    bt|c|²/(R²+h²) ≥ b(b−2)/[((b+1+g)/g)²+1] > 7/10.

After dividing numerator and denominator by b², the numerator increases and the denominator decreases for b≥25. The claimed lower bound thus follows by substitution at 25. This contradicts C₁₂<7/10 and completes the proof.

Run `python -IBS odd_replay.py` to verify the rational constant comparisons. The result is an obstruction for this particular affine-invariant family within the thirteen-facet problem.
