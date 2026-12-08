# Physical centroid exclusions across all 24 orders of tree 431

A single open neighborhood of planar normal projections meets every surviving canonical root order of ten-face tree 431 and excludes the proposed volume centroid throughout. Each of the twenty planar normal coordinates may vary independently by **1/200** about the reference in [tied.json](tied.json), after division of the reference coordinates by 10⁸. The ten components perpendicular to this plane are arbitrary. The conclusion also holds at the boundary of the box.

At the reference, labels at the same depth have equal root projections. The checker perturbs their axial coordinates by at most 4/1,000,000 to give each of the 24 orders strictly. It supplies a height for each label and verifies the actual blocker comparisons, dimension three, exposure of all ten normals, and all ten strict capped source conditions. These are feasibility witnesses for the normal constraints. The moment exclusion applies to every point in the box, including those witnesses.

The same exclusion holds around 24 additional projections, one strict control per order in [orders.json](orders.json). Twelve have radius **1/150** and twelve have radius **1/200**. Every listed center differs from the historical 431 projection by more than 1/3000 in the normalized root Gram row. All these exclusions concern regions of the orders. Tree 431 and all 24 orders remain open. [Historical section neighborhood](../ten-section-neighborhoods/README.md) · [Order census](../ten-431-projection/README.md)

## Letting all heights vary

Write each normal as (pᵢ,zᵢ). The central section in the plane of the first two coordinates has inequalities pᵢ·q≤1 for all i. At every point q of this polygon belonging to facet k, the three-dimensional point (q,0) belongs to that facet. For the nonnegative affine slack sₕ, the planar facet centroid inequality gives sₕ(q,0)≤3 Eₖ[sₕ]. Applying the same argument to 4−sₕ supplies the opposite bound. These restrictions constrain the source weights Mₕₖ=Hₖ Eₖ[sₕ] and the shared centroid cone fractions H. The divergence identities require Σ Hₖaₖ=0 and 3Σ Mₕₖaₖ=−aₕ. The constraints use their two planar coordinates and the usual individual caps.

The section replay encloses the perturbed line intersections by the [existing rational interval method](../ten-physical-mass/strict/README.md). In each of the 25 charts an integer combination of these inequalities has a strictly positive contradiction margin even after allowing each source row its full capped simplex. The displayed radii also work for entrywise perturbations of two normalized Gram rows, the root and the pivot specified in [sections.json](sections.json). An invertible common linear change of the two planar coordinates preserves the section obstruction when applied to a whole excluded box.

## A larger three-dimensional box from signed volume

Use the [historical planar 431 coordinates](../ten-all-source/planar-data/431.json) divided by 10⁸ and append heights (0,0,0,0,3/10,0,0,0,1,−1). Let Bᵢ be these ten three-dimensional rows. For any rows Qᵢ with every coordinate within **1/20** of Bᵢ, form K′={x : Qᵢ·x≤1 for all i}. For its true uniform centroid c′ the exact signed-volume bound gives

    (−5,−2,0)·c′ > 3/50.

To see this, fix an orthant with sign vector s. For any x in the orthant, each support functional Qᵢ·x lies between (Bᵢ−s/20)·x and (Bᵢ+s/20)·x. The body cut out by the plus signs is contained in K′, which is contained in the body cut out by the minus signs, within that orthant. Write g(x)=(−5,−2,0)·x. On g≥0 integrate g on the smaller piece, and on g≤0 integrate g on the larger piece. The sum is a lower bound for the signed first moment of K′. The larger pieces also give an upper volume bound.

The verifier checks boundedness of the pieces from their recession cones, enumerates every triple-plane intersection, and triangulates the convex hull of the incident vertices of each facet with nonzero support. The remaining planes pass through zero and give zero cone volume. For a tetrahedron with vertices 0,a,b,c, the integral of g equals its volume times (g(a)+g(b)+g(c))/4. Rational addition gives a signed integral exceeding 1.46 and a ratio to the upper volume strictly exceeding 3/50.

Every invertible linear image of the whole three-dimensional coordinate box retains the exclusion of zero as centroid, since its primal solid transforms by the inverse transpose. In particular the third normal coordinate can be rescaled by any common positive t, however small. All 24 additional strict controls above lie inside the image with t=1/1000. The signed-volume result controls a wider range of planar perturbations within this bounded three-dimensional chart. The preceding section boxes allow independent, unrestricted heights.

Run `python -IB replay.py` for the signed-volume computation and `python -IB sections.py` for all 25 section boxes and the small perturbations crossing every order. Both use standard Python with the sibling research packages. [Volume replay](REPLAY.txt) · [Section replay](SECTIONS-REPLAY.txt)
