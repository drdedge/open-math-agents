# Synchronized simple-vertex truncation of the 91 twelve-face controls

Remove two of the fourteen original Reshetov support planes, in all 91 ways. Each resulting twelve-face solid has twenty simple vertices. At any vertex P with neighbors Q1, Q2, Q3, cut its outgoing edges at P+t(Qj−P), where 0<t<1. Every one of these 1,820 continuous families has at least two strictly stable facets for uniform density. The plane direction depends on the vertex and control. The result concerns synchronized fractions along the three edges.

Run `python -B replay.py` in this directory. Input normals and offsets come from the sibling thirteen-construction/exact.py. The script uses Python standard-library rational arithmetic and tests all thirteen facets with subdivision where necessary.

Write W for six times the original volume, M for W times the original centroid, D for the sum of the three edge vectors from P, and Z for the absolute determinant of those vectors. The removed tetrahedron has six times volume Z t³ and centroid P+tD/4. Consequently the remaining centroid is (M−Z t³(P+tD/4))/(W−Z t³). The code checks all remaining vertices are on the retained side even for t=1, so the tetrahedron formula covers the full open interval.

For a fixed normal n whose plane offset is h+kt (k=0 for an original plane), let H be the plane's centroid-relative offset multiplied by W−Z t³. Its ascending power coefficients are

    hW−n·M, kW, 0, Z(n·P−h), Z(n·D/4−k).

Facet i has an interior orthogonal projection when, for every other j, the quartic (ni·ni)Hj−(ni·nj)Hi is positive. A nonnegative degree-four Bernstein coefficient vector with at least one positive entry proves strict positivity on the open interval. The refined check treats subdivision midpoints explicitly. Positive lower bounds on counts can come from different facet labels on different parameter intervals.

## Independent choices of the three edge fractions

For 1,808 of the 1,820 deletion–vertex pairs, the result also holds for all independent edge fractions t1,t2,t3 in (0,1). Twelve pairs remain undecided for these general cuts. The replay lists each by its deleted original face labels and by its three incident face labels in the remaining plane array, all indexed from zero.

On each parameter box, set f=Z product(t)/(W−Z product(t)). The exact centroid is c+f(c−P−sum(tj dj)/4), where c is the original centroid and dj=Qj−P. Monotonicity bounds f by its values at the opposite box corners. The first screen bounds each coordinate of the centroid using this expression. A second screen directly bounds a scalar projection of the centroid using the same expression. Both test every original face projection against the original planes and the cut plane at the three upper limits of the box. Its removed tetrahedron contains all removed tetrahedra in the parameter box. Consequently strict satisfaction of the upper-limit plane suffices throughout the box, provided the projection also lies within the original solid. Dyadic subdivision permits different stable facets in different boxes. No geometric assumption is made on the directions of the three incident edges.
