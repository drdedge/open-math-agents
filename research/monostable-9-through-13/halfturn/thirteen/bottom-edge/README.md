# Facets meeting the bottom edge

On the thirteen-face half-turn six-chain, normalize the root polar vertex to the upward unit axis. Write the other six paired constraints as |hᵢ·x| ≤ 1−bᵢz. Orbit six is uniquely deepest with b₆=−d, and 347/1000 ≤ d ≤ 481/1000. The stable root cuts at z=1.

**Only orbits four and five can meet the endpoints of the bottom edge.** This statement applies to every active plane at an endpoint, including ties. It permits unrestricted horizontal directions.

At z=−1/d the sixth strip collapses to a line. Every other strip has positive width there. Boundedness gives a nondegenerate segment with endpoints on some orbit j<6, necessarily with hⱼ independent of h₆. Write hᵢ=Aᵢh₆+Bᵢhⱼ for all i. At the bottom, |Bᵢ| ≤ (d+bᵢ)/(d+bⱼ) because at its endpoints the jth strip is tight. Equivalently j maximizes |det(hᵢ,h₆)|/(d+bᵢ) among i<6.

Above the segment and below the root, choose normalized square coordinates by h₆·x=(1+dz)X and hⱼ·x=(1−bⱼz)Y. The widths are positive. Put q=(1+dz)/(1−bⱼz), which increases strictly in z since d+bⱼ>0. The normalized strip constraints are

    |Aᵢ q X+Bᵢ Y| ≤ (d+bᵢ)/(d+bⱼ) + (bⱼ−bᵢ)q/(d+bⱼ).

For fixed (X,Y) in the unit square [−1,1]² each of the two inequalities is linear in q and holds at q=0. Thus normalized sections are nested by inclusion as q increases. Their area fraction F(z) is nonincreasing, and physical area is a fixed positive constant times F(z)w(z), with w(z)=(1+dz)(1−bⱼz). Consequently its mean height is at most that of w alone. Indeed Cov(z,F(z))≤0 for the probability measure proportional to w, by integrating (z−z′)(F(z)−F(z′))≤0 over independent heights. For zero physical centroid it follows that the first moment of w is nonnegative. Direct integration on [−1/d,1] gives

    ∫ z w(z) dz = (d+1)²[4d²−2d−bⱼ(3d²−2d+1)]/(12d³).

Hence bⱼ ≤ T(d)=2d(2d−1)/(3d²−2d+1). This necessary condition holds for arbitrary horizontal strip data with a unique bottom strip and one upper axial cap, regardless of the blocker tree.

For orbit i let α be its inclination and n its length. Prefix and suffix path products give n≤U=cos(α/i)^i and d≤UV, where V=cos((π−α)/(7−i))^(7−i). Each factor is nonnegative for a feasible path. Thus bᵢ≥min(0,U cos α). The function T increases throughout the stated band. The exact checker encloses α in tenths of a degree, bounds U and V from above on each interval, and evaluates T at the smaller of 481/1000 and their product. All retained intervals give bᵢ>T(d)+1/1000 for i=1,2,3. A Machin identity and rational Taylor bounds enclose the cosines.

Run `python -IB bottom_edge.py`. The replay output is in REPLAY.txt.
