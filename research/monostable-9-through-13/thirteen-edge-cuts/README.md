# Oblique cuts removing exactly the endpoints of an edge

Start with one of the 91 twelve-face solids obtained by deleting two of Reshetov's fourteen planes. Each has thirty edges. Consider a plane with precisely the endpoints A and B of one edge on its removed side and all other vertices on the retained side or on the plane. Every resulting thirteen-face polyhedron has at least two strictly stable facets for uniform density. The replay certifies all 2,730 deletion–edge families, with 2,585 eight-level interval certificates, 57 further sixteen-level interval certificates and 88 pairs of ordered distance-chart certificates. The additional rational control in control.json has thirteen facets, 22 vertices and exactly two strictly stable facets (indices 9 and 12).

Run `python -IB run.py` in this directory. The interval stage uses only integer and rational arithmetic in the standard library. The distance-chart stage uses NumPy and SymPy for exact polynomial and integer tensor operations. REPLAY.txt records the coverage and the exact classification of the control.

The neighbors other than B at endpoint A give two cut points U and V. The neighbors other than A at B give S and T. Choose the order so that A,B,U,S lie in one original face and A,B,V,T in the other. For a transverse cut the removed piece has two triangular faces AUV and BST and three quadrilateral faces. It triangulates into AUVB, UVBS and VBST. When a tip reaches a retained vertex, the same triangulation and moment identities follow by continuity, allowing tetrahedra of zero volume. One can approach any such cut by parallel cuts slightly closer to the removed endpoints. The four edge fractions lie in (0,1] and U,V,S,T are coplanar.

## Integer interval bounds

A dyadic parameter box specifies a segment on each of the four outgoing edges. Each tetrahedron's signed determinant is affine in each independently moving vertex, so its range lies between the minimum and maximum of the corner determinants. This bounds its sixfold volume. A linear function evaluated at four times its centroid is bounded by adding the function's upper values over its four vertices. Multiplying these bounds and subtracting the three contributions from the original moments certifies lower bounds on affine functions of the remaining centroid, after multiplication by its positive volume. This remains valid for every coplanar cut in the box.

For an original face with normal n and offset h, its projection of the centroid c clears another original plane (v,b) when

    (n·n)b − (n·v)h + ((n·v)n − (n·n)v)·c > 0.

An original face containing neither A nor B stays intact. For an affected original face, the line between the appropriate two upper-fraction tips separates the retained face from the largest region removable within this box. Requiring the projected point to clear this line certifies that it clears the true cut. This last test is affine in the centroid because its line normal is tangent to the original face. The replay bisects the four edge fractions, allows different stable original faces in different boxes and includes shared boundaries.

## Ordered endpoint distance charts

Stage 21 uses the ratio r of B's signed distance to A's signed distance from the cut plane. Choosing the order so that 0<r≤1 covers every cut in two charts. Let e1 and e2 be the two outgoing edge vectors at A and let e3=B−A. In this basis, relative to A, the cutting plane has equation

    X1/x + X2/y + (1−r) X3 = 1,

where x and y are the cut fractions on the outgoing edges at A. These are independent coordinates with 0<x,y≤1. The outgoing vector at B in the first common face has the form α e1+β e3, so its cut fraction is x r/(α+β x(1−r)). The other outgoing vector has the analogous expression using e2 and y. Each physical denominator is at least its positive numerator since the cut fractions lie in (0,1].

These formulas supply the exact moving cut face and the four coplanar tips. A box whose denominator-minus-numerator upper bound is strictly negative for an outgoing edge has no physical cuts. The verifier clears denominators by the product of the squares of the two denominators, which is positive everywhere physically admissible. It then uses the three tetrahedral volume and moment formulas and all thirteen projection tests. For plane normals nᵢ, relative unnormalized offsets Hᵢ equal to (offset minus normal times centroid) times a common positive factor, the directed margin is (nᵢ·nᵢ)Hⱼ−(nᵢ·nⱼ)Hᵢ. The verifier converts its coefficients to tensor-product Bernstein form and recursively subdivides. It includes x=1, y=1, r=1 and every shared subdivision boundary. A nonnegative tensor must have at least one positive coefficient on each included boundary stratum to certify strict positivity. If two candidate facets clear all planes except possibly each other, the closer supporting plane has a strictly interior projection. Its centroid projection clears the farther plane because their outward unit normals are distinct. The variable order for bisection is x,y,r.

The family identifiers store both deleted original plane indices and both triples of incident facet indices in the retained plane array, all indexed from zero. The verifier reconstructs and checks each of the 2,730 identifiers.
