# Three possible bottom-four root-projection orders on tree 349

Sort the sibling leaves 7, 8 and 9 by increasing height zᵢ=u·aᵢ. Then **the lowest four labels have weak order 7689, 7869 or 7896**. Every leaf has zᵢ < −49/200. The three cones from the volume centroid to these leaves together contain more than one third of the volume. Tree 349 remains open.

Run `python -IBS replay.py` to verify the height bound, cone-mass inequality and integer order certificates. [Replay transcript](REPLAY.txt) · [Prior trunk bounds](../ten-395-azimuth/README.md)

## A uniform upper bound on all three leaf heights

Write θ for the inclination of the depth-four parent a₆, q=tan(θ/4), n=|a₆| and E for its horizontal unit direction. The earlier trunk estimates give 77/125 < q < 821/1000 and n ≤ 1/(1+q²)². In direction w=−u−E/2 all nonleaves have support below 553/2000. Each leaf lies in the ball of radius n/2 about a₆/2.

Suppose that a leaf has z≥−49/200. For every λ≥0 its support at w is at most its ball support at w+λu plus 49λ/200. The resulting bound is

    (n/2)[√((1−λ)²+1/4)+(λ−1)cos θ−sin θ/2]+49λ/200.

The other two leaves use λ=0. The root-opposite average of the supports is 1/3, with each weight at most 10/27. After dividing the range of q into intervals of length 1/10000, choosing λ from 7/10, 3/4, …, 1 for the designated leaf gives a weighted average strictly below 1/3 on every interval. This contradiction applies to each leaf in turn and requires no ordering of heights. [Rational verifier](leaf_height.py)

## Horizontal projection of the depth-three predecessor

Every realization has **E·a₅ > 1/3**. More precisely, let x=−cos θ, s=sin θ and κ=x/s. There is a leaf with support at least 1/3 in direction −u−E/2 since the root-opposite average is 1/3 and every nonleaf has lower support. The open blocker ball forces n(√5+2x−s)>4/3. On the unit circle,

    (3x+4s)(√5+2x−s) ≤ 16.

Indeed A=(2x+s)/√5 and B=(−x+2s)/√5 satisfy A²+B²=1. The difference of the right and left sides is (1−A)(20+10A−5B)≥0. Consequently n>(3x+4s)/12. The blocker between 5 and 6 gives (E·a₅)s > n+xz₅. Since z₅≥−1/4, this proves

    E·a₅ > 1/3 + κ(z₅+1/4),       |a₆|² > (E·a₆)/3 − z₆/4.

## The middle trunk height is strictly negative

In every realization **z₅ < 0**. Use the critical tilt t=10/(9√3) and length L=7√7/(9√3). The angular support bound for a depth-two normal in direction −u−tE is exactly 1/3. Indeed, for β the angle of the tilted direction to u, cos(β/3)=√(3/7) by the triple-angle identity, and L cos³(β/3)=1/3. The support of 5 is at most 1/4 because E·a₅>0. The support of 6 only decreases from its bound at t=1/2. The root-opposite physical weight on 5 is strictly positive, so some leaf has support greater than 1/3.

As before set x=−cos θ and s=sin θ. The blocker ball of this leaf gives n(L+x−ts)>2/3. On the unit circle,

    7√7 s + 9√3 x s − 10s² ≤ 16.

To verify the inequality put A=(√3 x+2s)/√7 and B=(−2x+√3 s)/√7. Subtracting the left side from 16 gives (1−A)(28+14A−7√3 B)≥0, since A²+B²=1. Thus s(L+x−ts)≤16/(9√3), and n/s > 3√3/8.

The blocker then gives E·a₅ > 3√3/8+(x/s)z₅. But every depth-three normal satisfies E·a₅ ≤ 3√3/8+z₅/√3: the direction E−u/√3 has length 2/√3 and angle 2π/3 to u, giving the cap (2/√3) cos⁴(π/6). Since q>77/125>1/√3, θ>2π/3 and x/s>1/√3. The two inequalities contradict z₅≥0.

## The first two ancestors of either depth-four trunk

In tree 349, E·a₃ > 8/25 and E·a₄ > 13/25. In tree 395, with E defined there by the horizontal projection of a₇, E·a₄ > 4/25 and E·a₅ > 12/25. These inequalities apply irrespective of the projection order.

For the first ancestor, let m be its norm, z its height and e its E component. For an endpoint of norm n at angle β to this ancestor, the three remaining blocker edges give (n/m)^(1/3) ≤ cos(β/3) by the angular triangle inequality and concavity of log cos. Here n/m≥n>1/8, so the increasing branch of the triple-angle polynomial gives

    s e ≥ 4n − 3(m²n)^(1/3) + xz ≥ 4n − 3(m²n)^(1/3) + x m².

The last step is the first blocker. The right side increases with n for m≤1 and n>1/8. Given a rational lower bound N on n, the test for e>b reduces to positivity of (4N−sb+xv)³−27Nv on 0≤v=m²≤1, with positive cube base. The verifier bounds this convex cubic below by its midpoint tangent on 20 subintervals.

For the second ancestor, the two edges to the endpoint give s e ≥ 2n−m+xz. The two edges from the root give z≥2m²−m, by the same cosine argument with the double-angle formula. The maximum of (1+x)m−2xm² on 0≤m≤1 occurs at min(1,(1+x)/(4x)); it decreases with x on 0<x≤1 since a maximizer is at least 1/2. Using the established lower bounds on n and rational bounds on x,s over each inclination interval proves the stated constants. In particular the second-ancestor heights are positive on tree 349 (z₄>13/625) and above −12/625 on tree 395. [Exact two-tree checker](ancestors.py)

## From the height bound to the weak orders

The root-opposite weights of leaves 7, 8 and 9 sum to more than 341/456 by the [tilted support argument](../ten-395-azimuth/README.md). If T is the volume fraction of the three leaf cones, their source weights sum to at most 5T−4T^(4/3). This function is increasing up to T=1/3 and its value there is strictly below 341/456. Hence T>1/3. [Subset-mass bound](../ten-edge-covariance/SUBSET-MASSES.md)

All depth-one and depth-two projections are at least −1/8. Thus the three leaves and label 6 all precede labels 1 through 4. The depth-three label 5 satisfies z₅≥−1/4, whereas z₆<−5/16. A minimum is always a leaf. After fixing sibling order, the only ways for label 5 to precede leaf 9 start with 765, 7685 or 7865. The three exact weak-prefix certificates exclude all of them, including ties. [Deepest-leaf theorem](../ten-deepest-supports/README.md)

The certificates use common cone-mass and root-source weighted Gram matrices, extended to include E as in the [tilted moment model](../ten-395-tilted-orders/README.md). Every weight inherits the support bounds at w, the trunk constraints and the comparison z₈≤z₉. The lifted matrices also use the two leaf-sum lower bounds and the upper tangents to the subset-mass bound at T=(2/3)³ and T=(3/4)³ on subsets of leaves and their parent. These are nonnegative scalar weights multiplying the same Gram matrix. [Certificate verifier](replay.py)

## Full root-projection orders

Among the 360 possible completions of the three four-label prefixes, 69 integer Gram duals leave 51 full weak orders. The rank test includes the height bounds on labels 6 through 9 and the norm lower bound |a₆|>5/14. The analytic sign z₅<0 removes nine of these because labels 1, 3 and 4 have positive height. After any further weighted moment certificates, **42 full orders remain**. The list permits equalities wherever consistent with the displayed ordering. [Surviving orders](remaining.json) · [Gram verifier](ranks.py)
