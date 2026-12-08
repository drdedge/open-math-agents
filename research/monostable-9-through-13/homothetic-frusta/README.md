# Stable faces of an oblique frustum with centrally symmetric caps

Take a convex polygon with 2m sides that is centrally symmetric. Its second cap can be any positive homothetic copy in a parallel plane, with arbitrary translation in that plane. The convex hull of the two caps, with uniform density, has **at least two strictly stable faces whenever 2m≤18**. Moreover, neither cap can be the unique stable face for any number of sides. The result allows oblique shear, unequal cap sizes and a perpendicular foot on the boundary of a face. An invertible affine change of the solid preserves the stated geometric hypotheses.

The cap-size cutoff is sharp. Rational witnesses with twenty-sided centrally symmetric bases attain one stable facet. Thus the minimum is exactly **22 facets within the class of proper frusta with centrally symmetric homothetic caps**, and exactly **21 within the class of pyramids with a centrally symmetric base** by the corresponding pyramid lower bound. [Rational vertices, supporting planes and replay](../frustum-twenty/README.md) · [Pyramid lower bound](../pyramidal/CENTRAL.md)

For an arbitrary number of cap sides the same conclusion holds whenever

    b/(b+2) ≥ cos(π/(m+1))^(m+1),

where k in (0,1) is the linear scale of the smaller cap divided by that of the larger one and b=4(1+k+k²)/((1−k)(1+2k+3k²))−1. In particular a frustum with 20-sided caps satisfies the obstruction when k≥2/5. Equal-size caps give a translated prism, covered independently for every facet count by the [prism theorem](../oblique-prisms/THEOREM.md).

## Geometry of the normals

Assign parallel height coordinates 0 and 1 to the larger and smaller caps. At height z the section is a translate of the larger cap scaled by 1−(1−k)z. Its center varies affinely along a line through the virtual cone apex at height A=1/(1−k). The volume centroid lies on this line at height g=(1+2k+3k²)/(4(1+k+k²)), by integration with density proportional to (1−(1−k)z)². The height coordinate serves only for these affine ratios. All dot products and lengths below use the original Euclidean metric.

Translate the centroid to the origin and call the vector to the apex v. Normalize the halfspaces as a·x≤1. Let c point along the cap normal toward the apex and satisfy c·v=1. The larger-cap normal is −bc and the smaller-cap normal is tc, where b=(A−g)/g and t=(A−g)/(1−g). Here b≥3 because 4(1−k)g≤1, and b>t>0 because g<1/2. In fact t>1.

Each lateral plane passes through v, so its polar normal has the form c+uᵢ with uᵢ perpendicular to v. The projected uᵢ in the cap plane are a common positive multiple of the vertices of the polar of the centered base polygon. To see this, expand the inequality at a base point x₀+y, with x₀ the base center and y perpendicular to c. Both x₀ and v lie on the line of centers and uᵢ·x₀=0. Thus uᵢ·y≤1−c·x₀. Projection from v-perp to c-perp is invertible since c·v=1. Central symmetry of the base therefore pairs the uᵢ with their negatives, m positions apart around the cycle of lateral facets.

Use the direction of v as last coordinate, write c=(s,h) with h>0, and write the lateral normals as aᵢ=(wᵢ,h). The polygon of the wᵢ is centrally symmetric about s. Put S=|s|, R=max |wᵢ|, and choose w of length R. Its opposite vertex w′ is 2s−w. A weak blocker j of a face i satisfies aᵢ·aⱼ≥|aᵢ|². Between distinct normals this strictly increases the norm. A face with no weak blocker has its foot strictly in its relative interior.

## A cap cannot be the only stable face

Maximality of a=(w,h) among lateral normals gives |2c−a|≤|a| and hence a·c≥|c|². The large cap cannot weakly block a. If the small cap fails to be strictly stable it has a weak lateral blocker, because the two cap normals are antiparallel. Then |a|≥|aⱼ|>t|c|, and the small cap cannot weakly block a either. No lateral facet can weakly block this maximum. Thus when the large cap is stable, either both caps are strictly stable or a and the large cap are.

When the large cap fails to be strictly stable, one of its lateral blockers has norm strictly greater than b|c|. The maximum lateral normal therefore has larger norm than both caps and is strictly stable itself. This also rules out a unique stable small cap.

## The opposite vertex gives a second stable lateral facet

Suppose the large cap fails to be strictly stable. Some lateral vertex w₀ satisfies (−bc)·(w₀,h)≥b²|c|², or

    −s·w₀ ≥ bS²+(b+1)h².

In particular S>0. Its reflected vertex 2s−w₀ forces R≥(b+2)S+(b+1)h²/S. Consequently R>(b+2)S, and |w′|≥R−2S>b|c|. For the last strict inequality use √(S²+h²)≤S+h²/(2S) and h>0.

At w′ and at every lateral vertex of at least that planar norm, neither cap can weakly block. A nonstrict lateral foot has a weak blocker on an edge neighbor because the four neighboring planes define its quadrilateral facet. Such a blocker must therefore be one of its two lateral neighbors. Lateral blocking strictly increases the planar norm, since all lateral normals have the same last coordinate. If w is the only strictly stable facet, following these blockers from w′ must reach w along one of the two simple arcs of their cycle. Each arc has exactly m edges.

Put d=w/R. Write β for the angle between w′ and −d. Each blocking edge has angular change θⱼ<π/2 between planar directions and satisfies |w_old|≤|w_new|cos θⱼ. Since −w′·d≥R−2S>0, β is acute. The triangle inequality for angular distance gives β+Σθⱼ≥π. Concavity of log cosine and multiplication of the edge inequalities imply

    b/(b+2) < (−w′·d)/R ≤ cos β · ∏ cos θⱼ ≤ cos(π/(m+1))^(m+1).

This proves the general taper criterion. For m≤9, one can use an additional fact: q=w′/R lies in the disk |q+d|=2S/R<2/(b+2)≤2/5. The path from q to d has at most nine edges and its planar norm satisfies the very same successive cosine inequalities. The exact [nine-edge disk certificate](../pyramidal/CENTRAL.md) excludes this configuration. It uses only these disk and path conditions. This gives the eighteen-side conclusion also at tapers where the simple cosine comparison is insufficient.

Run `python -IBS replay.py` for the disk certificate, the 20-side comparison and rational twelve- and thirteen-facet examples with both caps unstable.

A separate argument covers every homothetic frustum whose base has an interior centroid foot on every edge, including a regular eleven-gon. It uses the axial extrema of the lateral normals and does not require central symmetry. [Stable-edge theorem](REGULAR.md)
