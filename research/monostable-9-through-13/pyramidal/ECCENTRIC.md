# An eccentricity obstruction for oblique pyramids

Let P be a full-dimensional homogeneous pyramid, with volume centroid at the origin. Write its inequalities a_i·x≤1, with base normal a_0. Let v denote its apex. The vectors u_i=a_i+a_0/3 for lateral faces lie in the two-dimensional linear plane perpendicular to v. Use its physical Euclidean norm. Let K be their convex hull, let R=max_i |u_i|, and choose a unit vector e with Re in K. If

    max_i |u_i·e_perp| ≤ R/12,

then **at least two distinct facets are strictly stable**. There is no restriction on the number of sides, on the height, or on the shear of the base normal relative to this plane. In particular any counterexample must violate this strip condition for every farthest radius of its lateral polygon K. This eccentricity is measured in the lateral polar plane of the particular image under consideration.

## The planar factor two

The base area centroid is −v/3 by the pyramid centroid formula. Thus a_0·v=−3 and a_i·v=1 for every lateral face. For a base point x=−v/3+q, with q perpendicular to a_0, the inequalities become u_i·q≤4/3. Consequently the orthogonal projection of K onto a_0-perp is 4/3 times the planar polar of the base centered at its area centroid. The projection is an isomorphism between these two linear planes because a_0·v≠0.

For any convex polygon B centered at its area centroid, −B/2 is contained in B. In a test direction with support values −l and L, triangulate B from a vertex at −l. Every triangle centroid has coordinate at most (−l+2L)/3, so l≤2L. Polarity and the linear isomorphism above give −K/2 contained in K.

## Splitting the lateral normals

Choose the last coordinate along v and write −a_0/3=(s,h) with h>0. The lateral normals are (u+s,h), and the base normal is −3(s,h). Put S=|s|. A facet with polar a is strictly stable if a·b<|a|² for every other polar vertex b.

First suppose the base is strictly stable. A lateral normal a of greatest lateral norm cannot be blocked weakly by another lateral normal, by strict Cauchy–Schwarz for distinct equal-length vectors. If a·a_0≥|a|², then |a_0|>|a| because the two vectors are distinct. It follows that |(a+a_0)/2|>|a|, whereas −(a+a_0)/2 belongs to the lateral hull by −K/2⊂K. This is a contradiction.

Now suppose the base foot fails to lie strictly inside its facet. Some u∈K satisfies

    s·u ≤ −4(S²+h²).

In particular S>0 and r=|u|>4S. For a planar unit direction f, divide the shifted lateral vertices w=u_i+s according to the sign of w·f. Write W=max_i |w·f_perp|. Suppose each open half contains a vertex of norm at least 3S and strictly greater than W. In each half choose a vertex of largest norm. It strictly dominates every other same-half vertex in the foot test by Cauchy–Schwarz. For a vertex w' in the opposite half or on the dividing line, w·w'≤W²<|w|². The common h cancels in every lateral comparison. The base is strictly unable to block either maximum because

    |(w,h)|² − (w,h)·a_0 = |w|² + 3w·s + 4h² > 0

when |w|≥3S. We therefore obtain two strictly stable lateral faces.

If R≥8S, use f=e. The points Re and −Re/2 belong to K. The shifted polygon reaches both sides of the dividing line to absolute f-coordinate at least R/2−S≥3S, and hence each half contains a vertex achieving that bound. Meanwhile W≤R/12+S<R/2−S.

If R<8S, take f=u/r for the base blocker u above. On the positive side the shifted polygon reaches at least r−S>3S. On the negative side, −u/2∈K gives reach at least

    r/2−s·f ≥ r/2+4(S²+h²)/r > 3S.

The final inequality follows from r>4S and (r−4S)(r−2S)>0. If α is the angle from e to f, |sin α|≤R/(12r). For every z∈K this bounds

    |z·f_perp| ≤ R/12 + R |sin α| ≤ (R/12)(1+R/r) < R/4 < 2S,

where r>4S and R<8S. Thus W<3S after translation by s. Both halves again meet the sufficient conditions, completing the proof.
