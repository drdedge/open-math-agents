# A necessary cap-area disparity for a unique stable cap

Suppose a homogeneous 13-facet polyhedron is the convex hull of two positive-area polygons in parallel planes. If one cap is its only strictly stable facet and the other twelve feet lie strictly outside their facets, the stable cap must be the larger one. The calculation below gives an initial threshold of 3.73402270963027… for the ratio of its area to the opposite cap's area. A sharper count of the normals along the path raises this threshold to 4.2938697676. [Sharpened path bound](../antipodal-paths/README.md) This statement allows arbitrary side-face incidences and all affine images. A stable side remains possible when the cap-area test fails.

Put the cap planes at heights 0 and 1 by a common rescaling of the height coordinate for integration. The section at height t is the Minkowski sum (1−t)P+tQ, with area (1−t)²A+2t(1−t)M+t²B. Here A and B are the cap areas and M is the planar mixed area. The centroid height is therefore (A+2M+3B)/(4(A+M+B)). The mixed-area inequality gives M≥√(AB). For B≥A the centroid is at height at least 1/2, and its distance to the lower cap divided by its distance to the upper cap is

    (A+2M+3B)/(3A+2M+B) ≤ (1+2r+3r²)/(3+2r+r²),  r=√(B/A).

For the stability calculation use the Euclidean polar normals p_i of the centroid-translated body, with unit right sides. A violated inequality j at the foot of i gives p_i·p_j>|p_i|² and hence |p_i|/|p_j|<cos(angle(p_i,p_j)). The norm strictly increases along each blocker path, which must therefore end at the unique stable cap. That cap must have larger polar norm than the opposite cap and thus smaller centroid-support distance and greater area. Traverse a blocker path from the opposite cap to it. The k≤12 edges have positive acute or zero angles whose sum is at least π since the endpoint vectors are antipodal. Concavity of log cos gives |p_opposite|/|p_root|<cos(π/k)^k≤cos(π/12)^12. The final bound also follows by adjoining zero angles to reach twelve terms before applying Jensen's inequality.

Write c=cos(π/12)^12=((2+√3)/4)^6. Combining the two inequalities requires

    (3c−1)r²−2(1−c)r−(3−c)>0.

Thus the exact lower bound for B/A is the square of the positive root of this quadratic. If B=A the two polar norms agree, directly ruling out a cap root. The same argument for fixed length k substitutes cos(π/k)^k for c. Because the physical cap-distance ratio is strictly less than three, every cap-rooted path from the opposite cap has length at least five.
