# Arbitrary simple-vertex truncation of the 91 twelve-face controls

Remove two of the fourteen original Reshetov support planes, in all 91 ways. Each resulting twelve-face solid has twenty simple vertices. At any vertex P with neighbors Q1, Q2, Q3, cut its outgoing edges at P+t(Qj−P), where 0<t<1. Every one of these 1,820 continuous families has at least two strictly stable facets for uniform density. The stronger result below covers every plane cutting the same three edges in their relative interiors, allowing independent choices of their fractions.

Run `python -IB replay.py` in this directory. Input normals and offsets come from the sibling thirteen-construction/exact.py. The script uses rational arithmetic (the multivariate stage requires NumPy and SymPy) and tests all thirteen facets with subdivision where necessary.

Write W for six times the original volume, M for W times the original centroid, D for the sum of the three edge vectors from P, and Z for the absolute determinant of those vectors. The removed tetrahedron has six times volume Z t³ and centroid P+tD/4. Consequently the remaining centroid is (M−Z t³(P+tD/4))/(W−Z t³). The code checks all remaining vertices are on the retained side even for t=1, so the tetrahedron formula covers the full open interval.

For a fixed normal n whose plane offset is h+kt (k=0 for an original plane), let H be the plane's centroid-relative offset multiplied by W−Z t³. Its ascending power coefficients are

    hW−n·M, kW, 0, Z(n·P−h), Z(n·D/4−k).

Facet i has an interior orthogonal projection when, for every other j, the quartic (ni·ni)Hj−(ni·nj)Hi is positive. A nonnegative degree-four Bernstein coefficient vector with at least one positive entry proves strict positivity on the open interval. The refined check treats subdivision midpoints explicitly. Positive lower bounds on counts can come from different facet labels on different parameter intervals.

## Independent choices of the three edge fractions

All 1,820 deletion–vertex pairs have at least two strictly stable facets for every independent choice t1,t2,t3 in (0,1). Two interval screens certify 1,808 pairs. A tensor-product Bernstein test certifies the remaining twelve. The replay lists those twelve by their deleted original face labels and their three incident face labels in the remaining plane array, all indexed from zero.

On each parameter box, set f=Z product(t)/(W−Z product(t)). The exact centroid is c+f(c−P−sum(tj dj)/4), where c is the original centroid and dj=Qj−P. Monotonicity bounds f by its values at the opposite box corners. The first screen bounds each coordinate of the centroid using this expression. A second screen directly bounds a scalar projection of the centroid using the same expression. Both test every original face projection against the original planes and the cut plane at the three upper limits of the box. Its removed tetrahedron contains all removed tetrahedra in the parameter box. Consequently strict satisfaction of the upper-limit plane suffices throughout the box, provided the projection also lies within the original solid. Dyadic subdivision permits different stable facets in different boxes. No geometric assumption is made on the directions of the three incident edges.

### The twelve tensor-product Bernstein certificates

Work in coordinates relative to P. Set U=t1 t2 t3, K=W−ZU, and L=M−WP−ZU sum(tj dj)/4. The centroid relative to P is L/K. For the cut facet choose its normal n so that n·di=−ZU/ti for each i. These three identities yield a polynomial normal by summing the signed cross products of the other two edge directions, weighted by their two cut fractions. Its relative offset is −ZU. Every other relative offset is its original offset minus ni·P.

With Hi=K hi−ni·L, all directed projection margins (ni·ni)Hj−(ni·nj)Hi are polynomials in three variables. The verifier converts their exact rational power coefficients to integer multiples of their tensor-product Bernstein coefficients. It uses dyadic de Casteljau subdivision. A nonnegative coefficient tensor certifies strict positivity if its restriction to each required box stratum has at least one positive coefficient. Shared subdivision boundaries are included, and the six original cube boundaries are omitted.

If one strict facet is established and two other candidates clear every plane except possibly each other's, at least one of those two is strictly stable. Indeed, take the one whose support plane lies closer to the centroid. Its projected point lies strictly on the inner side of the other plane: its component along the other's unit outward normal is strictly less than its own distance, which is at most the other's distance. Distinct facets cannot have the same outward unit normal. This test resolves boxes where the identity of the second stable facet changes within a box.
