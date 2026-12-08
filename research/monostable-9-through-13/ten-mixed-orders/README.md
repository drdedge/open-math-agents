# Mixed facet moments for tree 112

Run `python -IB replay.py` in this directory. The checker uses standard Python and the sibling ten-physical-roots and ten-112-conditions packages. It excludes all eight remaining bottom-four orders of canonical tree 112, with parent array (0,0,0,3,4,5,6,6,8). The combined ten-face census increases to 671 of 719 trees excluded. Forty-eight remain. The all-source first-moment classification still has 49 survivors.

The direct mixed-moment cases are 8769, 8796, 8967 and 8976. The mixed ray covariance test excludes 8679. Orders 7869, 7896 and 8697 each require a fifth projection at facet 5; all alternatives are verified in the replay. Capped mixed moments close 78695 and 86975. On 78965 the same volume and planar covariance rows close the order after adding the first-moment source rows for 1 and 5. All three models use second moments for sources 0 and 3.

Write Hₖ for the physical cone volume fractions, with sum one. Let sᵢ(x)=1−aᵢ·x and μᵢₖ=Hₖ Eₖsᵢ, where Eₖ averages over facet k. The first-order model, rays and edge fluxes are those in ten-physical-roots. The new moment variables use sources i=0 and j=3. Every listed scalar variable is represented after multiplying by the common normal Gram X.

For each facet introduce Uᵢₖ=Hₖ Eₖsᵢ²/4 and Mᵢⱼₖ=Hₖ Eₖ(sᵢ sⱼ)/4. These variables lie in [0,10/27] since each slack lies in [0,4] and μᵢₖ≤10/27. Each vanishes if a factor is the defining slack of the facet. The two 20-by-20 blocks and the joint 30-by-30 block are expectations of the outer product of (1,sᵢ) or (1,sᵢ,sⱼ), tensored with the normal Gram and multiplied by Hₖ. The divergence theorem with a constant vector times a quadratic slack polynomial, using centered volume mean E sᵢ=1, gives

    6 Σₖ Uᵢₖ aₖ = −aᵢ,
    12 Σₖ Mᵢⱼₖ aₖ = −aᵢ−aⱼ.

For a source i, radial integration gives 4Σₖ Uᵢₖ=1+(5/3) Var(sᵢ). The bounds 1/15≤Var(sᵢ)≤3/5 imply 5/18≤Σₖ Uᵢₖ≤1/2. For a nonnegative affine slack or its complement f, the sharp wall bound in tree-278-final/SECOND-WALL.md, rescaled to sum Hₖ=1, gives

    100 Hₖ Eₖ f² ≤ 31 Σₗ Hₗ Eₗ f² + (62/3)(E f)².

The variance bounds and square moment formulas use the same normalization as nine-moments/derivation.md after dividing facet weights by three. Multiplication by any nonnegative normal shape inequality gives a valid row.

On a convex planar facet Fₖ and an attained point y, the planar divergence theorem applied to (x−y)f(x)g(x) gives 4Eₖ(fg)≥f(y)Eₖg+g(y)Eₖf for nonnegative affine f,g. The model applies this to the selected slacks and their complements. For a single f with values in [0,4], the two choices g=f and g=4−f give the two same-source bounds. For mixed factors the expectation Hₖ Eₖ(fg) also multiplies the Gram as a positive semidefinite block, and multiplies the homogeneous shape inequalities.

For an affine f, write m=Eₖf and d=f(y). Triangulating from y yields 8Eₖf²+2dm≥d²+9m². On each triangle, conditional on a point of its opposite edge, the interpolation parameter t away from y has density 2t on [0,1]. Integrating and minimizing the variance of the edge values gives the displayed inequality by averaging. Replace the squares on the right by the integer tangents 2ud−u² and 18vm−9v² for u,v=0,…,4. At a supported ray y=w/(w·aₖ), multiplication by the positive denominator gives precisely the remaining linear rows.

All independent lifted entries beyond X have absolute value at most X₀₀ in a physical realization, since the variables are masses at most one times normalized Gram entries bounded by one. The replay checks rational dual residuals with these bounds and positive definiteness by integer elimination.

For 7869 and 7896 the fifth root-projection candidates are 1,2,3,4,5 by exact interval comparisons from ten-112-conditions. The first-order edge Gram certificates exclude 1,3,4. The unmarked leaves 1 and 2 are exchangeable. For the resulting orders ending in 5, the model applies the same wall cap to all four products of selected slacks and complements. With τₖ=Hₖ Eₖ(fg), T=Στₖ and m=(E f)(E g), write c=31T/100+31m/150. Each τₖ≤c. Let A,B,C be the three smallest root scores xₖ=a₀·aₖ among potentially nonzero product weights. Filling A and B to the cap gives Στₖ xₖ≥c(x_A+x_B)+(T−2c)x_C. This bound follows by subtracting x_C from all scores even when T−2c is negative. Constant-vector divergence supplies 3Στₖaₖ=−b(E g)aᵢ−d(E f)aⱼ for f=a+b sᵢ, g=c₀+d sⱼ. The checker combines these identities directly in the lifted Gram rows.

For the mixed ray covariance test, write q=(s₀,s₃), m=Eₖ q, B=Eₖ qqᵀ and d=q(y). Applying the triangular variance inequality above to each real linear combination of the two slacks gives 8B+dmᵀ+mdᵀ≽ddᵀ+9mmᵀ. Its Schur form, multiplied by HₖD with D=w·aₖ>0, has two scalar lower diagonal entries HₖD and 9HₖD. The cross columns are HₖDd and 9HₖDm. Similarly let T=ΣₖHₖBₖ and let e=(w·a₀,w·a₃). Since T−11ᵀ=(5/3)Cov(q) and the centered volume covariance dominates yyᵀ/15 for each y∈P, the matrix with top block 9D(T−11ᵀ), cross column e and lower entry D is positive semidefinite. These two matrices use existing lifted coordinates.
