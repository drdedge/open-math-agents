# Monostable pyramid and frustum with centrally symmetric 20-sided caps

The two rational solids have 21 and 22 facets respectively. Each has exactly one stable facet, and the perpendicular centroid foot strictly violates a supporting inequality on every other facet. Together with the lower bounds for centrally symmetric caps with at most 18 sides, the examples attain the minimum facet counts for the pyramid and proper unequal-cap frustum classes.

## Coordinates and construction

Run `python -B verify.py` with ordinary Python 3. The script gives eleven planar vertices from the rational polygon, indexed 0 through 10. Reflection through the midpoint s of vertices 0 and 10 completes the twenty vertices v in cyclic order. The verifier checks every vertex against each edge, with strict inequalities off its endpoints. This proves convexity, distinct extreme vertices and positive area. The center s is interior by full dimension and symmetry.

Put h=1/1000, c=(s,h), and use the lateral polar normals aᵢ=(vᵢ,h). Each normal defines a halfspace aᵢ·x≤1. The large cap has normal −bc and the small cap has normal tc, with rational b and t given as functions of the cap ratio in the script. For the pyramid the latter plane meets the apex alone and is omitted.

Write λ=c·x and X=(x₁,x₂). On a level plane the twenty inequalities become (vᵢ−s)·X≤1−λ. Thus sections for λ<1 are translates and scaled copies of the polar of the centrally symmetric polygon conv(vᵢ−s), with the same planar embedding for every level. Each of its twenty sides is active. The cap ratio is the exact ratio of these scale factors at the upper and lower levels. The pyramid's upper section at λ=1 is a single point. The positive ratio 1/100 gives a nondegenerate frustum.

## Independent exact checks

The map from (X,λ) to x is linear with constant Jacobian. Every section has mean X=0 and sectional area proportional to (1−λ)². The exact integral of λ(1−λ)² between the two cap levels vanishes, giving uniform-volume centroid x=0.

The verifier also builds every primal vertex by intersecting each pair of successive lateral supporting planes with the relevant cap. It checks face incidence and every halfspace at every vertex, checks central symmetry on each polygonal cap, triangulates every face and checks positive tetrahedral volume and exactly zero total first moment. This independently recovers the volume centroid from the boundary triangles.

At the origin the foot on the plane with normal a is a/(a·a). The maximum of a·b−a·a over all other normals b is negative precisely for a strictly stable facet. The verifier checks the sign facet by facet. Both examples have stable lateral facet 10, and the smallest absolute value of these maxima is 95551/312500000.

## Fixed-plane deletion experiment

`deletion_screen.py` uses NumPy to enumerate every subset of the indicated cardinality, recomputes the cross-sectional area centroid by the polygon shoelace formula and translates each polar support to the volume centroid. The mean scale factor 1−λ is one. The boundedness test uses the exact cyclic indices of antipodal directions. The normal stress comparisons use double precision. The second-stability margin in `DELETIONS.txt` is the smallest absolute second negative blocking score over all subsets in a row, after clearing the positive support denominators. The scan covers only deletions of planes of these specific solids in the given coordinates.

`affine_deletions.py` tests the bistable 13-facet subsets, choosing either stable facet as root, preserving the original best blocker for every originally blocked facet and trying every other facet as blocker for the second stable facet. It uses floating-point linear programming with positive-definiteness cuts. This search samples blocker assignments and does not exclude other affine images.
