# Expanding the bottom strip and comparing positive moments

Let the least polar component be −d on orbit six. At negative height y=−s/d and positive height t, use the section comparison in [the two-section proof](../../upper-band/README.md). The bottom strip expands by p=(1+dt)/(1−s), and the other strips expand by at most g=(1+et)/(1−es/d). Here e is the greatest of zero and their downward components. Write h₆ for the length of the horizontal part of the bottom normal.

Enlarge just the bottom strip in the section at y by the factor p/g. The area of this new intersection is at most p/g times the old area. Indeed, the chords of the intersection of the other strips parallel to the bottom strip have even lengths that decrease away from their common center. The enlarged intersection contains a disk of radius at least the smaller of the original five nonbottom halfwidths and (1−es/d)/h₆. For the bottom strip this follows from

$$
 (p/g)(1-s)/h_6=(1+dt)(1-es/d)/[(1+et)h_6] ≥ (1-es/d)/h_6.
$$

The same argument applies to a box upper bound for e, capped at d. The verifier uses a lower bound on this disk radius R depending only on s. In particular its reciprocal is bounded above by chords between consecutive endpoint bounds, since the minimum of the six affine halfwidth bounds for a fixed configuration is concave. Cut the enlarged intersection by the narrowest positive-height nonbottom strip scaled back by g. The original two-section cap applies to this disk. The section at t is contained in the result scaled by g, producing the bound

$$
 A(t) ≤ p g\,[1-(1-\min(1,W(t)/(gR)))^2]A(y).
$$


Split the positive axial first moment at height 1/2 and write u for the fraction below that height. The weighted Jensen bounds of the [slice integration](../fork-five/README.md) apply separately to each half. For negative slab i let aᵢ and bᵢ be the rounded-down slab weight divided by the corresponding rounded-up denominator from the early and late positive intervals. Relative to the entire positive first moment, the magnitude of the negative first moment is at least

$$
 d^{-2}\sum_i \max(a_i u,b_i(1-u)).
$$

The same u applies on every slab. This convex piecewise-linear sum attains its minimum at some bⱼ/(aⱼ+bⱼ) with positive denominator. At either outer endpoint all nonconstant terms near it have the same directed slope, unless the minimum is already attained at a breakpoint or the function is constant. The integer checker evaluates all breakpoints by cross multiplication. Zero-weight slabs contribute zero. The earlier unsplit lower bound also remains valid.

The enhanced verifier uses 64 negative and eight positive slabs. All products and sums used by the integer replay trap signed overflow. A split selects both closed children regardless of the floating-point score used to choose their common boundary.
