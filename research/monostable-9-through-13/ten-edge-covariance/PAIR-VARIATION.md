# Total variation between two facet-source rows

Let P be a full-dimensional polytope in dimension d with uniform volume probability and centroid 0. For nonnegative affine functions f,g with E f=E g=1, one has

    E|f−g| ≤ 1.

For each facet j, let h_j be its cone-volume fraction and c_j its area centroid. The two probability rows M_fj=h_j f(c_j) and M_gj=h_j g(c_j) satisfy

    TV(M_f,M_g) = (1/2) Σ_j |M_fj−M_gj| ≤ (d+1)/(2d).

In particular the three-dimensional bound is 2/3 and applies to every pair of normalized physical facet slacks. An equivalent formulation bounds the absolute difference between the two rows' masses on each common subset of columns.

To obtain the row estimate, sample Y on the boundary by first choosing facet j with probability h_j and then sampling uniformly on that facet. Independently choose R on [0,1] with density d r^(d−1). Then RY is uniform in P by cone integration. In particular EY=0, and the rows sum to 1. As f(0)=g(0), their difference is linear. The triangle inequality on each facet gives

    Σ_j h_j |f(c_j)−g(c_j)| ≤ E|f(Y)−g(Y)| = ((d+1)/d) E|f(RY)−g(RY)|.

## Reducing the bulk estimate to one dimension

Suppose a counterexample exists. Write b=|f−g|−(f+g)/2 and a=f−g. The measure has E a=0 and E b>0. As long as the support has dimension at least two, simultaneously bisect its mass and its integral of a+C where C is chosen to make this density positive. Both closed halves keep mean a zero. Select one whose conditional mean b is at least its previous value, and repeat. For the bisection, rotate a normal in any two-dimensional plane of the affine hull, placing a median hyperplane at each orientation. The imbalance of the second integral depends continuously on the angle and reverses sign at the opposite orientation. A log-concave probability has a positive density in the relative interior of its support unless it is a point mass, so these medians are unique, and hyperplanes in the affine hull have zero measure.

The nested compact convex sets have original mass tending to zero within this stage, so their intersection has smaller dimension. A weak subsequential limit of the conditional probabilities is supported on that intersection. It preserves the equality E a=0 and the original positive lower bound on E b by continuity. Log-concavity is preserved by convex restriction and by weak limits, as follows by applying the defining set inequality to neighborhoods of compact sets. Repeat in the new affine hull. A point is impossible because there f=g≥0 implies b≤0. The process therefore gives a measure on a segment with E a=0 and E b>0. In dimension three the starting uniform measure is also 1/3-concave by Brunn–Minkowski. The same restrictions and weak limits preserve this stronger set inequality, so the interval density p has concave square root. The details of this last passage, including endpoints and non-atomicity, are in [the facet cap proof](../ten-physical-roots/derivations/facet-cap.md).

Choose an affine coordinate U on the segment with range [0,1], and put m=EU. Divide f,g by their common positive segment mean. A zero common mean would contradict E b>0. Then f=1+s(U−m), g=1+t(U−m). Nonnegativity at both endpoints gives

    −1/(1−m) ≤ s,t ≤ 1/m,
    E|f−g| ≤ E|U−m|/[m(1−m)].

It remains to prove E|U−m|≤m(1−m).

## Direct polynomial proof for uniform volume in dimension three

For a probability density p on [0,1] with concave square root, its mean is in [1/4,3/4]. Comparing √p to √3(1−u) gives the lower bound by a single crossing, and reflection gives the upper bound. A matching-mean affine-square density exists among

    q_r(u) = 3(1−u+ru)²/(1+r+r²),      0≤r≤∞,
    m = (1+2r+3r²)/(4(1+r+r²)).

Indeed this mean is continuous with the required endpoint values. The difference √p−√q_r is concave. If the densities differ, equal mass and equal mean force p−q_r to have negative, positive, negative signs in order, allowing intervals of equality. For any convex test function, subtract its secant at the two crossings. The remainder is nonpositive between the crossings and nonnegative outside, so its integral against p−q_r is nonpositive. The secant has zero integral against that difference. Taking the test function |u−m| thus bounds its p-mean by its q_r-mean.

Direct integration, splitting at m, yields

    m(1−m)−E_{q_r}|U−m|
      = (r−1)²(r²+2r+3)(3r²+2r+1)(5r⁴+16r³+18r²+16r+5)
          / [512(r²+r+1)^5] ≥ 0.

The infinite endpoint follows by reflection. This completes the three-dimensional proof.

## Extension to log-concave probabilities

The bulk inequality holds for every compactly supported log-concave probability on its affine hull. On the segment above, reflect U if necessary so m≤1/2. Choose a matching-mean density q proportional to exp(−ku) on [0,1]. Such a k≥0 exists because the mean varies continuously from 1/2 to 0. The difference log p−log q is concave on the open interval, so the same two-crossing argument bounds E_p|U−m| by E_q|U−m|. For k=0 the latter is 1/4=m(1−m).

For k>0 set

    z=k/(exp(k)−1),     w=k/(1−exp(−k)),
    x=1−z=km,           y=w−1=k(1−m).

Here 0<x<1 and y>0. Because w/z=exp(k) and w−z=k, one has log(1+y)−y=log(1−x)+x. Integration of 2(U−m)_+ under q gives

    k² E_q|U−m| = 2(1+y)[exp(−x)−(1−x)].

Thus the desired inequality is equivalent to exp(−x)≤1−x(1+y/2)/(1+y). The right side increases with y. To bound y below, put y₀=3x/(3−2x) and

    D(x)=log(1+y₀)−y₀−log(1−x)−x.

Then D(0)=0 and D'(x)=4x⁴/[(1−x)(x+3)(3−2x)²]≥0. Since log(1+y)−y decreases for y>0, it follows that y≥y₀. At y₀ the required right side becomes

    S(x)=(x²−4x+6)/(2(x+3)).

Now S(0)=1 and S'(x)+S(x)=x³/[2(x+3)²]≥0. Thus exp(x)S(x)≥1, proving the inequality. The argument also extends the bulk result to unbounded log-concave support when f,g have finite positive means: restrict to increasing compact balls, divide each function by its own conditional mean, and pass to the limit using integrability.

## Sharpness and exact checks

An eight-facet triangular prism with a slight outward crease suffices to approach 2/3. Use centered homothetic triangular sections with scales 1, 1+ε and 1 at heights 0, 1/2 and 1, interpolating linearly. Reflection in the middle plane and the section centroids give the volume centroid at height 1/2. The two cap slacks are 2z and 2(1−z). Every facet lies in one of the closed halfspaces cut by z=1/2, giving equality in the facet triangle inequality for their difference. The section areas converge uniformly to a constant as ε tends to zero, so E|4z−2| tends to 1 and the cap-row total variation tends to 2/3. There are three genuine lower trapezoids, three upper trapezoids and two caps whenever ε>0.

For ε=1/10000 the exact row distance is 600040001/900090003. A separate ten-face prism control with altered facet means passes every individual source-subset bound and the rank-four first-moment equations but gives 415/597>2/3 for the two cap rows. This separates the pairwise bound from those conditions. Run `python -IBS pair_variation.py` for the polynomial identity, the rational separation and the eight-facet sharpness checks.
