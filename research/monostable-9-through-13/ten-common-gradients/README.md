# Geometric restrictions on the shared part of two source rows

The gradient of the minimum of two physical facet slacks gives a barycenter equation for their common mass. Applied to archived ten-face normals, this equation eliminates neighborhoods of **all 50** planar and spatial controls associated with surviving trees. Thirty-five of the controls admit rational row systems satisfying all individual capped barycenter equations and every pair and triple overlap bound. [Earlier comparison](../ten-common-overlap/README.md)

These exclusions concern the centering and geometry of particular polar normals. The normals can move outside the certified neighborhoods without changing the blocker tree. The archive represents 39 planar controls and 11 spatial controls, with overlapping tree labels.

## A divergence identity

Translate a uniform convex polyhedron P of volume V to its centroid, and write its halfspaces as aⱼ·x≤1. Put hⱼ=area(Fⱼ)/(3V|aⱼ|), the volume fraction of the cone over facet j. For source i write fᵢ(x)=1−aᵢ·x and Mᵢⱼ=hⱼ meanⱼ fᵢ. For a set S of distinct sources put g(x)=minᵢ∈S fᵢ(x), and define

    cⱼ=hⱼ meanⱼ g,       pᵢ=Pr(fᵢ(X)=g(X)),       X uniform in P.

Distinct slacks tie only on sets of zero volume. The cⱼ are nonnegative, vanish on j∈S, and satisfy cⱼ≤Mᵢⱼ for all i∈S. The pᵢ form a probability distribution. Integration of the gradient gives

    3 Σⱼ cⱼ aⱼ = −Σᵢ∈S pᵢ aᵢ.

Indeed partition P according to which slack is minimal. On each cell the gradient is −aᵢ. Applying the divergence theorem component by component and summing cancels the interior boundaries because g is continuous. On Fⱼ the outward unit normal is aⱼ/|aⱼ|. The exterior integrals divided by V give the left side. The [common mass proof](../ten-edge-covariance/COMMON-MASS.md) also gives Σ cⱼ≥1/3 for a pair and ≥1/9 for a triple. It bounds the integrated minimum itself since g(RY)=1−R+R g(Y).

A more detailed representation sets tᵢⱼ to the hⱼ-weighted fraction of Fⱼ on which fᵢ is minimal. Ties on any facet have area zero: equality planes pass through the interior centroid and cannot coincide with a supporting facet plane. Radial integration gives Σⱼ tᵢⱼ=pᵢ and Σᵢ tᵢⱼ=hⱼ. The source-i facet belongs to its own minimizing sector, hence pᵢ≥hᵢ. For a pair, Grünbaum's centroid halfspace inequality also gives 27/64≤pᵢ≤37/64. These extra selector bounds are unnecessary for the fifty exclusions below.

## Upper bounds that are already negative

Use the ordinary cap C=10/27 on each Mᵢⱼ. Treating projected coordinates as aⱼ also works since every vector equality projects linearly. For S containing two labels, take any vector v and any nonnegative αᵢⱼ with Σᵢ∈S αᵢⱼ≥1+3v·aⱼ on j outside S. Set all α to zero on S. For arbitrary scalars βᵢ and vectors dᵢ the gradient identity and the ordinary source barycenters give

    Σ cⱼ = Σ cⱼ(1+3v·aⱼ) + Σ pᵢ v·aᵢ
          ≤ maxᵢ∈S v·aᵢ
             + Σᵢ∈S [βᵢ − dᵢ·aᵢ/3 + C Σⱼ≠ᵢ (αᵢⱼ−βᵢ−dᵢ·aⱼ)₊] = U.

The first term uses only that the selectors form a probability distribution. For the other terms use cⱼ≤Mᵢⱼ, row sums equal to one, and Σⱼ Mᵢⱼ aⱼ=−aᵢ/3. In each archived case the checker verifies U<0, contradicting even nonnegativity of the common mass. This applies to every permitted selection of source rows at those normals.

When every coordinate moves by at most ρ, the right side increases by at most Lρ, with L=4‖v‖₁+(4/3)Σ‖dᵢ‖₁. The perturbation in the gradient identity costs at most (3Σcⱼ+Σpᵢ)ρ‖v‖₁≤4ρ‖v‖₁ by evaluating its two terms at the fixed reference coordinates. Each ordinary barycenter similarly costs (4/3)ρ‖dᵢ‖₁. With input coordinates scaled by their reference maximum absolute entry, **ρ=1/1000000** works for all fifty certificates. The weaker of the recorded margins gives a case-specific radius −U/(2L). Planar controls permit arbitrary values of the untested perpendicular coordinates.

Run `python -IBS replay.py` for the integer and rational certificate verification. The verifier identifies the full control set from the earlier tree and coordinate archives. Run `python -IBS physical.py` for a separate direct integration of 200 pair and triple partitions on two rational three-dimensional solids. It clips each actual facet polygon by the equality planes and checks both the selector probabilities and the vector identity.

## Products and a constant comparator

For another facet slack fₗ, write Dⱼ=hⱼ meanⱼ(g fₗ), q=E_P g and Pᵢₗ=E_P[fₗ 1_{i minimizes}]. The same piecewise divergence argument, applied to g fₗ, gives

    3 Σⱼ Dⱼ aⱼ = −q aₗ−Σᵢ∈S Pᵢₗ aᵢ,        q=(1+3Σ cⱼ)/4.

Each Dⱼ≤4cⱼ, and Dⱼ vanishes on the labels of S and on l. For fixed l, Σᵢ Pᵢₗ=1, while Σᵢ Pᵢᵢ=q. On the cell of source i, Pᵢᵢ≤Pᵢₗ. Since this cell is a cone cut out by the comparisons through the centroid, radial interpolation of the slack gives pᵢ/4≤Pᵢₗ≤13pᵢ/4. The bounds use 0≤fₗ≤4. The bulk subset integral argument also gives Pᵢₗ≤4pᵢ−3pᵢ^(4/3). Its tangent at p=z³ is the linear upper bound (4−4z)pᵢ+z⁴. Run `python -IBS products.py` for forty exact checks including direct integration of the affine products on actual facet triangles.

One may also take g=min(1,fᵢ). In this case cⱼ≤min(hⱼ,Mᵢⱼ) and cⱼ≥Mᵢⱼ/4 because fᵢ≤4. The gradient barycenter becomes 3Σ cⱼaⱼ=−p aᵢ for the halfspace probability p=Pr(fᵢ<1). The angular positive part of 1−fᵢ is homogeneous about the centroid, so 1−Σ cⱼ equals (4/3) E_P[(1−fᵢ)₊]. The two centered positive and negative parts have the same expectation. The [volume tail estimate](../ten-edge-covariance/SUBSET-MASSES.md) gives E_P[(fᵢ−1)₊]≤(3/4)⁴ and hence Σ cⱼ≥37/64.

A numerical test added product gradients from S={0,3} with auxiliary slacks from both source labels and the minimum root label. On the remaining unrestricted tree-718 minimum labels 5, 6 and 7, all three tests returned AlmostSolved. These runs did not yield an exact exclusion.
