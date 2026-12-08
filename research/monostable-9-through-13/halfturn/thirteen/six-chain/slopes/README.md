# Six-chain controls with arbitrary transverse slopes

The six input rows give the center of a box of projected face coefficients in millionths. The first column is the positive horizontal coefficient and the second is the vertical coefficient. Each coefficient can vary independently by the same supplied radius, also in millionths. The data round the projected coordinates of a numerical six-chain control. The verifier checks the box itself and requires no external control file.

Assume the upper axial plane is at height 1, and the other twelve planes are the six half-turn pairs. Select a horizontal coordinate in which all six horizontal projections are nonzero, flipping each pair to make its coefficient positive. Write the strips as

    |x + m_i y| ≤ r_i(z) = (1 − b_i z)/h_i.

The domain in height is [−1/d,1] for d=max(−b_i) and the inputs |b_i|<1. A bounded body has two distinct slopes. A shear and transverse rescaling normalize the slope extrema to 0 and 1, multiplying every horizontal area by the same constant. Reflection interchanges the extrema so fifteen unordered pairs suffice. The other four slopes range freely in [0,1].

For y≥0 the intersection of six x intervals has length equal to the positive part of the least upper endpoint minus the greatest lower endpoint. Taking both orders of each pair gives

    A(z)/2 = ∫₀∞ [min_{i≤j}(r_i(z)+r_j(z)−|m_i−m_j|y)]₊ dy.

Central symmetry accounts for the factor two. On each slope box use the upper pairwise distances for a lower estimate of the area and the lower distances for an upper estimate. Diagonal distances are zero. Both estimates are integrals of piecewise linear functions. The verifier takes their lower envelope in order of increasing gap, keeping the lines with increasing crossing locations on the positive y axis, then sums the exact trapezoid integrals to the zero crossing.

For the negative moment substitute s=−dz. On each of 192 equal s slabs, take lower bounds on all six radii using the smallest b, the denominator extremum of d appropriate to its sign, and the largest h. A radius may be bounded below by zero. On positive t=z slabs use upper bounds from the smallest b and h. Both slab bounds use the endpoint giving the worst value for the sign of b. Radius rounding is outward to millionths and slope distances are integer multiples of 1/64. The chosen coordinate scaling multiplies every computed half-area by the same positive constant. Each slab area is rounded outward once after exact rational integration. The weights 2k+1 are proportional to the exact integrals of height on these slabs. In that common scaling the verifier requires

    negative moment in s > (upper bound on d)² × positive moment in t.

This strict inequality implies the actual axial centroid is below zero. Every leaf must close for success. A successful run excludes every transverse slope choice for its projected coefficient box. Other projected coefficient boxes require their own checks.

Compile with C++17 and GMP. From this directory run

    g++ -std=c++17 -O2 -Wall -Wextra -ftrapv verify.cpp -lgmpxx -lgmp -o /tmp/six-chain-slopes
    /tmp/six-chain-slopes 100 <control.txt

The argument is the independent half-width of each of the twelve coefficient intervals in millionths. Exit status 0 certifies coverage, 1 indicates an unresolved box and 2 indicates invalid numeric inputs. The run closed 288 leaves in 561 nodes, with zero unresolved boxes.

For an arbitrary box supply six rows of four integers, each in millionths, ordered as horizontal lower bound, horizontal upper bound, vertical lower bound, vertical upper bound. Use

    /tmp/six-chain-slopes --box <box.txt
    /tmp/six-chain-slopes --box 470470 470670 <box.txt

The optional final integers intersect the coefficient-implied interval for d with a known interval. In this mode the conclusion applies only to bodies satisfying that additional interval. The lower endpoint of the resulting d interval must be positive. The verifier terminates at the first unresolved leaf.

Native integers store grid coordinates, coefficients and rounded radii. Horizontal coefficients must be at least 1/100. All positive-side radii are at most 200 million after scaling. The verifier caps lower-bound negative-side radii at the same value, which preserves their inequality. Twice the sum of any two stored radii is therefore at most 800 million. GMP handles crossing locations, integrals and the final moment comparison. The program checks the area conversion to signed long. The maximum slope-box subdivision has four binary subdivision coordinates at six bits each.

For correlated coefficient bounds, supply outward strip radii computed elsewhere. With `--radii Dhi`, input consists of 192 rows in ascending height-slab order. For each row supply the six upper positive-side radii followed by the six lower negative-side radii. Both use the same slab index k, with t or s in [k/192,(k+1)/192]. All radii and the axial depth upper bound Dhi are in millionths. Each radius must be between 0 and 200 million in those integer units. Certification in this mode assumes the supplied table bounds hold.
