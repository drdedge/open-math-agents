# Excluding the height-five tail of nine-face tree 205

More generally, no homogeneous monostable body has a shortest blocker tree with exactly one vertex at depth four, exactly one at depth five, and no deeper vertices. Any number of vertices through depth three are allowed. For tree 205 the two deep vertices are 7 and 8 with parent 7 blocking child 8.

Let a₀ be the unit upward root vector, and let a be the depth-four vertex and b its child. Write n=|a| and θ for its inclination from the vertical. If its horizontal component is nonzero choose the horizontal unit vector e pointing along it, otherwise take any horizontal unit e. Set w=−a₀−tan(9°)e. Since w·(−a₀/3)=1/3, a centered polar configuration must support this value as the weighted mean of w·a_k over all faces, with weights μ_k=S_{k0}/3; these sum to one and satisfy Σ μ_k a_k=−a₀/3. The affine covariance theorem and the four-dimensional lift give 0≤μ_k≤2/5 for every k. See covariance.md for the complete proof.

At any depth ≤3, Jensen on the blocker angles and the final inclination relative to w gives w·a_k≤C=sec(9°)cos((180°−9°)/4)^4. Indeed the norm is at most the product of the step cosines and the actual dot adds the cosine of the endpoint's angle to w. Their angle sum is at least 171° by the triangle inequality; extend a shorter chain by zero steps, then apply concavity of log cos. For a positive dot all relevant angles are less than 90°. A nonpositive dot already satisfies the bound.

The two deep projected values satisfy

    w·a = n F,         F = −cos θ − tan(9°)sin θ,
    w·b ≤ n (F + sec(9°))/2,         n ≤ cos(θ/4)^4.

The second inequality is the support of the blocker ball |b−a/2|≤n/2 in direction w. The norm bound follows by Jensen along the four-step chain. Consequently the largest possible weighted mean of all projections, at fixed θ,n, is bounded by the maximum of three quantities. If both deep values are ≤C the bound is C. If just one exceeds C the bound is (2 max(w·a,w·b)+3C)/5. If both exceed C the bound is (2(w·a+w·b)+C)/5. This reasoning only uses the two individual 2/5 weight bounds; it does not assume which face minimizes axial support.

Run `python shape205.py`. The standard-library checker proves a rational enclosure of π by Machin's series, subdivides [0°,180°] into 1,800 closed inclination intervals, and computes outward rational upper bounds for the two deep values and their sum. When the coefficient of n is negative it uses zero as an upper bound; otherwise it uses the largest permitted n. The largest of all checked bounds is the fraction

    19792273097021400122227350476140725080578055561202873 /
    59541520193410571289062500000000000000000000000000000

which is less than 1/3. This contradicts the required weighted mean, and excludes the entire tree.
