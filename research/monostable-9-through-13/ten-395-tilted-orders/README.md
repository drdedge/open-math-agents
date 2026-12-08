# Root-projection order restrictions in tree 395

For canonical tree 395, fixing the lowest leaf as 8 by sibling symmetry leaves **61 full root-projection orders**, listed in [remaining.json](remaining.json). The result permits ties. Every surviving four-label prefix is one of 8793, 8796, 8937, 8973 and 8976. Their mirrors interchange 8 and 9. The tree remains open. The trunk also satisfies the inclination and horizontal projection bounds below.

Run `python -IBS replay.py`. The checker verifies the earlier root-order Gram duals and the fourteen two-source tilted moment certificates. It checks the six short-prefix duals that reduce 13 four-label orders to five, the exact Gram comparisons that reduce the five prefixes to 141 full orders, and eight further tilted moment duals for fifth labels. It requires only the standard library and sibling research packages. [Deepest-leaf reduction](../ten-deepest-supports/README.md) · [Replay transcript](REPLAY.txt)

Write the unit root normal as u, put zᵢ = u·aᵢ, and let E be the unit vector along the horizontal projection of a₇. For the tilted direction w = −u−E/2, use the upper bounds 553/2000 on faces 1, 2, 4 and 5, 1/4 on face 6, 27/100 on face 7, and 705/2000 on faces 8 and 9. Face 3 has w·a₃ ≥ 39/140. The horizontal projections satisfy E·a₆ ≥ 0 and E·a₇ ≥ 1/10. All bounds follow from the sibling azimuth proof; weak versions suffice here. [Tilt derivation](../ten-395-azimuth/README.md)

The base model uses the Gram matrix X, mass-weighted Gram matrices HₖX and source-weighted Gram matrices μₕₖX, together with their nonnegative complements. Enlarge each positive semidefinite matrix to include E. Its extra column consists of its scalar weight times the nine values E·aᵢ and the zero root entry. Its new diagonal entry is the scalar weight times the root entry. This is precisely the corresponding weighted Gram matrix, homogeneous under a common rescaling of the normals and E. For every weight, multiply the tilted inequalities by the same weight. The weighted projection columns have the same mass and source sums as the existing coordinates. Taking the scalar product with E gives the additional source and mass balance equations. These are necessary conditions for every physical realization. [Shared mass and source equations](../ten-physical-roots/derivations/facet-cap.md)

## Inclination and norm of the depth-four trunk

Write n=|a₇|, θ for its inclination to u and q=tan(θ/4). The two additional tilted directions yield

    493/1000 < q < 4/5,     z₇ < −1/6,
    37/100 < n < 13/20,     E·a₇ > 3/20,     E·a₆ > 3/25.

Here is the polynomial argument used by the replay. For wₜ=−u−tE let L=√(1+t²), D=(1+q²)², C=−1+6q²−q⁴ and S=4q−4q³. Then −cos θ=C/D, sin θ=S/D, and n≤1/D. The support of 7 is n(C−tS)/D. The blocker ball bounds either child's support by nH/(2D), where H=C−tS+LD≥0. In particular every child has support at most H/(2D²). In these upper bounds one may replace L by a rational upper bound.

For t=1/2 every face other than 3 and the two children has support below 553/2000. The depth-three cap for 3 is L(1+√((1−1/L)/2))²/4<423/1000. Its root-slack weight is at most 10/27. Thus some child has support greater than U=477/1700, since (10·423/1000+17U)/27=1/3. Rational polynomial positivity on 0≤q≤12/25 shows H/(2D²)<U, giving q>12/25. On the rest of the interval 14UC>H, and nH/(2D)>U gives −z₇=nC/D>1/7. Also n≤1/D<2/3. The blocker inequality gives |b₇|(E·a₆)>n²−z₆z₇≥n²−n/4 because z₆≥−1/4, z₇<0 and |z₇|≤n. Consequently E·a₆>n−1/4≥1/12. [Half-tilt polynomial checks](trunk.py)

For t=3/10 the depth-three cap is M=3425/10000. The depth-two cap and the support of 7 are below 29/100 by the three-cosine and trunk polynomial checks. Face 6 has support ≤1/4 since E·a₆>0. Thus only face 3 among nonleaves can exceed U=(9−10M)/17. Some child must exceed U by the root average and the cap 10/27 on face 3. On 0≤q≤493/1000 the replay verifies 2UD²>H. On 493/1000≤q≤1 it verifies 12UC>H. Therefore q>493/1000, z₇<−1/6 and n<13/20.

For t=1/5 the depth-three cap and the support of 7 are below M=308/1000. The two children have combined root weight at most 20/27, so some child exceeds V=(9−7M)/20. On 4/5≤q≤1 the replay verifies 2VD²>H. On the resulting interval for q it verifies 2VD>(37/100)H and 2VS>(3/20)H. As nH/(2D)>V, these facts yield n>37/100 and |b₇|=nS/D>3/20. Using E·a₆>n−1/4 gives the last claim. Each polynomial is checked after a rational affine substitution on ten closed subintervals. [Additional tilted directions](angles.py)
