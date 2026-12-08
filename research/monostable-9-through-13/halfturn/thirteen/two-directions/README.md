# Two horizontal strip directions are impossible

Any homogeneous thirteen-face half-turn monostable candidate on the remaining six-chain must have at least three distinct unoriented horizontal normal directions. On some open interval of heights its sections have at least six sides. The certificate covers the full 347/1000 ≤ d ≤ 481/1000 band from the [six-chain reduction](../six-chain/README.md), where the root plane is z=1 and the sixth orbit has the unique axial minimum −d.

Run `python -IB replay.py` with Python and a C++17 compiler. The driver checks every one of the 31 unordered nontrivial bipartitions of the six paired orbits. The printed ratios are outward integer bounds in millionths. [Replay output](REPLAY.txt)

## Parallelogram section areas

For orbit i put bᵢ=nᵢ cos αᵢ and hᵢ=nᵢ sin αᵢ, its axial component and positive horizontal length. Its horizontal strip has perpendicular half-width rᵢ(z)=(1−bᵢz)/hᵢ. Suppose the two direction classes are G and H, and write W_G(z)=minᵢ∈G rᵢ(z), with W_H defined likewise. The angle φ between the classes is fixed and has nonzero sine by boundedness. Every section is a parallelogram of area 4 W_G(z)W_H(z)/|sin φ|. Hence it suffices to show that the negative axial moment of P(z)=W_G(z)W_H(z) exceeds its positive moment. The checker proves M₋(P)/M₊(P)>21/20 for each possible G and H from the path angle and norm bounds alone.

The converse about section shape uses genuine facets. Throughout the open axial interval each section has nonempty interior and varies continuously in the Hausdorff metric, as follows from convexity and interpolation with a section on either side. All edge directions come from a finite set. If every section were a parallelogram, its unordered pair of normal directions would be locally constant. Indeed, a sequence approaching an interior height with a different pair has a subsequence with that pair fixed. A limit of those parallelograms with nonempty interior still has the same pair, contradicting the assumed change. Connectedness then makes the direction pair constant throughout the interval. Each genuine nonhorizontal facet intersects the sections in a positive-length boundary segment for an open range of heights: restrict the height function to its two-dimensional relative interior. A third facet direction therefore contradicts the constant pair. The same limit argument shows that a non-parallelogram section persists on an open interval. Central symmetry forces at least six edges there.

## Ratio bound

Put y=−s/d, with s and t in [0,1], and partition each of s and the positive height t into 32 equal slabs. For a given i∈G consider rᵢ(y)/W_G(t). Its lower bounds include both

    (1+bᵢs/d)/(1−bᵢt)       and       rᵢ(y)/W_G(t),

where the second expression is evaluated with an independent lower bound for the numerator and an upper bound for the minimum group width at the positive height. The first expression follows from W_G(t)≤rᵢ(t), and increases with bᵢ throughout the axial band. The checker takes the larger lower bound and then the minimum across i∈G. Multiplying the bounds for the two classes gives a lower bound Lₖₗ for P(y)/P(t) on each pair of slabs k,l.

Let M₊=∫₀¹ tP(t)dt. At every s in slab k, M₊≤P(−s/d) Σₗ (2l+1)/(2·32²Lₖₗ). Integrating s over the slab and including the change of variables y=−s/d gives

    M₋/M₊ ≥ (1/d²) Σₖ (2k+1) / [Σₗ (2l+1)/Lₖₗ].

A zero lower bound permits discarding that negative-height slab. Every retained ratio and its integration are rounded in the direction that weakens the result.

## Enclosures and scope

The [six-chain angle bounds](../six-chain/README.md) give nᵢ≤U and nᵢ≥d/V on each inclination bin. The verifier combines prefix and suffix cosine-product bounds with the shared rational tangent bound. For each strip it encloses bᵢ using the appropriate endpoint of its norm interval for the sign of cos αᵢ. On a negative slab it also uses (1/nᵢ+(s/d)cos αᵢ)/sin αᵢ and (1−s)/(U sin αᵢ) as lower width bounds. On a positive slab it uses both (1−bᵢt)/hᵢ and (1/nᵢ−t cos αᵢ)/sin αᵢ. The narrowest upper width in a group bounds W_G. An unavailable or very large direct upper bound disables this comparison, while the same-strip comparison still applies. Capping a lower width, omitting an unusable slab or admitting implausible orientations all weaken the inequalities. The rational quarter-degree trigonometric table comes from the sibling rotational-rings verifier. Floating-point scores only select which box coordinate to subdivide. All certificate bounds use outward integer arithmetic with signed overflow trapping and 128-bit intermediates for the reciprocals in the quadrature.

## A quantified neighborhood of two directions

The following extension covers directions outside the exact two-direction case. Its radius depends on the physical strip widths of the individual candidate. Fix a partition G,H with orbit six in G. Take the unit direction e of orbit six and a unit direction f of a designated representative j in H. Require σ=|det(e,f)|>0. Let ε be the greatest angle in radians from each unoriented horizontal normal in G to e, or in H to f, measured using its nearer sign. Set

    m = min(1/2, min over i≠6,j and −1/d≤y≤0 of rᵢ(y)/(W_G(y)+W_H(y))).

Then ε ≤ σm/64 excludes a centered candidate. In particular this gives a positive angular neighborhood for each fixed set of strip lengths and axial coefficients with a unique bottom. Indeed rᵢ stays positive for every included i, and W_H stays positive on the negative interval. The minimum can be computed at endpoints and at changes of the minimizing strip in either group: each ratio is linear-fractional between those heights.

To prove the claim use δ=1/64. Write a signed unit direction u=αe+βf. For a member of G the deviations of (α,β) from (1,0) are each at most ε/σ by Cramer's rule, since |u−e|≤ε. For H use (0,1). At each negative height y the rectangle

    |e·x|≤W_G(y)/(1+δ),     |f·x|≤W_H(y)/(1+δ)

lies inside every strip. For the two representative directions this follows directly. For each other direction the error in its support on the unscaled rectangle is at most (ε/σ)(W_G+W_H)≤δrᵢ, and the coordinate belonging to its own group is bounded by W_G or W_H, at most rᵢ. Thus A(y)≥4P(y)/[σ(1+δ)²].

At each positive height choose the two strips attaining W_G and W_H. Their absolute determinant is at least σ−2ε≥σ(1−δ), using m≤1/2 and the triangle inequality on determinants of unit vectors. Their intersection gives A(t)≤4P(t)/[σ(1−δ)]. The negative-to-positive moment ratio is therefore at least (1−δ)/(1+δ)² times the verified reference ratio. This exceeds one because (1+δ)²/(1−δ)=4225/4032<21/20.
