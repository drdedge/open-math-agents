# The long covariance axis on ten-face tree 431

Normalize the longest polar normal to |a₀|=1 and write the volume covariance eigenvalues as λ₁≥λ₂≥λ₃. Every realization of tree 431 satisfies **λ₂<2.12**. Together with the [sibling separation bound](../ten-431-grouped-facets/README.md), this confines the largest physical variance to a single axis almost parallel to the root facet. For its unit eigenvector e and v=a₈−a₉ the bounds below hold.

| Increasing root projection on the three leaves | λ₁/λ₂ greater than | Absolute value of e·a₀ less than | Fraction λ₁(e·v)²/(vᵀΣv) greater than |
|---|---:|---:|---:|
| 4,8,9 | 4.11 | 0.077 | 75.6% |
| 8,4,9 | 5.14 | 0.068 | 80.5% |
| 8,9,4 | 6.61 | 0.059 | 84.8% |

The siblings may be exchanged. These are necessary restrictions. The tree remains open. An exact rank-three family with a stationary capped flow permits unbounded leading eigenvalue under the vertex and facet covariance bounds. [Relaxation and replay](relaxation/README.md)

## The opposite ray and a midpoint of the path

Let d=maxᵢ(−a₀·aᵢ). Centering gives d≥1/3. Along a path of k edges the negative root projection is at most cos(π/(k+1)) to the power k+1 for k≥1. Tree 431 has height four, so a minimizer lies at depth four and d≤cos(π/5)⁵<34657/100000. Denote the last rational upper bound by C. These path bounds follow by applying concavity of log cos to the turns and the angle between the endpoint and −a₀. [Path estimates](../ten-431-projection/README.md)

The opposite ray hits the body at y=−a₀/d. Coning from y gives a random boundary point B such that EB=−y/3 and E[BBᵀ]=5Σ/3. Positivity of its covariance shows that Σ⪰La₀a₀ᵀ for L=1/(15d²). Every facet normal satisfies aᵢᵀΣaᵢ≤c=3/5. [Cone calculation](../ten-431-grouped-facets/README.md) · [Facet variance bound](../ten-physical-roots/derivations/moments.md)

Take the middle normal of the chosen four-edge path. Write it as n(a₀ cos α+p sin α), where p is unit and perpendicular to a₀. Put u=cos((π−α)/3). The two initial turns bound n≤cos²(α/2)=(1+cos α)/2. The two final turns together with the angle to −a₀ give d≤nu³. Here 1/2≤u≤1 and cos α=3u−4u³. The endpoint angles with sin α=0 fail the two displayed path inequalities for d≥1/3, so p is defined.

Set D=Σ−La₀a₀ᵀ. For the seminorm induced by D, the triangle inequality applied to the expression for the middle normal gives

    pᵀΣp = pᵀDp ≤ (√c/n + |cos α|√(c−L))²/sin²α = W.

Indeed the middle normal has squared D-seminorm at most c, and the root has squared D-seminorm at most c−L. Also |pᵀΣa₀|≤√((c−L)W). Thus the covariance on span(a₀,p) has largest Rayleigh quotient strictly below T whenever

    W<T,       (T−c)(T−W)>(c−L)W,       c<T.

These are the two-dimensional positive-definiteness tests after taking absolute values of both coordinates. The min–max characterization of λ₂ extends this upper bound to the middle eigenvalue of the full covariance.

The checker covers (u,d) with closed cells of width 1/5000 in each variable. It drops cells violating d≤(1+cos α)u³/2 and bounds 1/n by u³/d. The polynomial 3u−4u³ decreases on [1/2,1], so its endpoint values enclose the cosine. Each surviving cell verifies the positive-definiteness tests for T=53/25 with rational arithmetic and outward square-root rounding.

## Leading axis and its direction

The grouped facet certificate gives vᵀΣv>0.3925 and Euclidean bounds |v|²<D₀, where D₀ is 0.045, 0.036 or 0.028 in the respective orders. Hence λ₁>0.3925/D₀ and the contribution of the two shorter axes to vᵀΣv is at most λ₂|v|². This gives the first and third numerical columns.

Use the common value L₀=1/(15C²) and apply Cauchy–Schwarz for Σ−L₀a₀a₀ᵀ to e and a₀. Writing x=e·a₀ gives

    (λ₁−L₀)² x² ≤ (λ₁−L₀x²)(c−L₀).

Thus x²≤λ₁(c−L₀)/[(λ₁−L₀)²+L₀(c−L₀)]. This decreases with λ₁ above √(L₀c), as its derivative has the sign of L₀c−λ₁². Substituting each lower bound on λ₁ gives the alignment column.

Run `python -IB replay.py` in this directory. It verifies the path cells and the three numerical corollaries and reruns the neighboring grouped-facet certificate. [Replay output](REPLAY.txt)
