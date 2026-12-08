# Ten-facet tree 575 requires mass on its short arm

On canonical tree **575**, the tip of the short arm, label 3, must receive **more than 1/180** of the opposite-source weight from label 4. In a homogeneous three-dimensional realization its centroid-to-facet pyramid must contain **more than 1/720 of the volume**. Label 6 cannot minimize the root projection. The remaining candidates are 7, 8 and 9. The parent array is [0,1,2,1,4,5,6,7,8], and the tree remains open.

Run `python -IBS replay.py` in this directory. The checker regenerates the canonical parent array, verifies five integer duals with 239 positive-definite blocks, and checks the angular estimate on 1,800 closed intervals. [Exact transcript](REPLAY.txt)

## The short-arm tip must contribute

Let p=a₄, s=|p|, u=p/s and let e be the unit vector perpendicular to u pointing along the transverse component of a₈. Take any perpendicular unit e when that component is zero. For w=−u−tan(6°)e write fₖ=w·aₖ/s. The four exterior labels are 0, 1, 2 and 3. Beyond p the tree is a single chain with labels 5 through 9.

For x=0,1,2 the three unconditional duals exclude X₄ₓ+(b−11/200)X₄₄−(11/200)Xₓₓ≤0 at b=7/25. The fourth dual gives the same exclusion at b=3/5 for x=3. These strict inequalities ensure s>0. Put z=|aₓ|/s. From tan(6°)<11/100 and 2z≤1+z² we obtain fₓ≤−X₄ₓ/X₄₄+(11/100)z < b. The duals use source 0 for x=1 and sources 0,1,4 for the other labels.

Replace f₃ by min(f₃,7/25). All four resulting exterior projections are at most S=7/25. The descendants at distances one through three also satisfy this bound since sec(6°)cos((180°−6°)/4)⁴<S. The two deeper projections are bounded jointly using the inclination of a₈ and the blocker ball of a₉. The rational angular calculation yields a clipped mean upper bound U<1/3, as printed in the transcript. The checker bounds either of the two deep projections and their sum on every inclination interval, then tests zero, one and two weights above S under the cap of 10/27. [Tilted-tail derivation](../eleven-pivot-tail/README.md)

The genuine opposite-source distribution has weighted mean 1/3 in this projection. Restoring label 3 raises the mean by at most μ₄₃(3/5−7/25). Hence μ₄₃≥(1/3−U)/(3/5−7/25)>1/180. The physical slack formula gives μ₄₃≤4H₃, proving the volume fraction claim. [Facet masses and source weights](../ten-physical-mass/README.md)

## Excluding one root minimizer

If label 6 minimizes the root projection, the root opposite-source equation gives X₀₆≤−X₀₀/3. With this row and all minimum comparisons, the fifth dual reduces the upper bound for f₃ to 7/25. The clipped mean bound U now holds for the genuine distribution, contradicting the opposite-source equation. The path angle bound excludes depths zero through three as candidates for the root minimum. The surviving labels lie at depths five through seven.

## The edge from 1 to 4 is constrained in angle and length

Put n=|a₄|/|a₁| and let γ be the angle between a₁ and a₄. The checker establishes

    20° < γ < 50°,     X₄₄ > (23/25)X₁₄,
    X₄₄ > (2/5)X₁₁,   X₁₄ > (41/100)X₁₁.

Here a₄ is a child of a₁, so n≤cosγ. The first Gram bound says n>(23/25)cosγ. The other two lower bounds concern n² and n cosγ respectively.

To obtain the upper inclination bound and all three Gram bounds, use the opposite-source equation at label 1. The root is its parent, labels 2 and 3 form a branch of length two, and labels 4 through 9 form the other branch. The longest path from 1 has length six. Write F(b,δ)=max(0,cos(δ/b))ᵇ. Since the unit root makes an angle of at least 90° from −a₁, equivalently a₁ makes an angle of at least 90° from the negative root, the root-source equation gives 1/|a₁|≤3F(7,90°). Its perpendicular component relative to a₁, divided by |a₁|, is at most √((3F(7,90°))²−1)<231/100, using the root edge for the axial component.

Tilt at label 1 against the transverse component of label 4 by α. The normalized root projection is at most −1+(231/100)tanα. The bounds for labels 2 and 3 are secα F(2,180°−α) and secα F(3,180°−α). For label 4 and its m-step descendants, m=0,…,5, the bounds are n secα F(m+1,180°−|γ−α|). These follow by the blocker path and the angle of a₄ to the tilted direction. [Anchored projection inequality](../anchored-projection-families/README.md)

The replay subdivides γ∈[0°,90°] into intervals of width 0.1°. On each interval it assumes the complement of one of the asserted upper-angle or lower-Gram bounds, computes the resulting upper bound on n, and selects a tilt making the three-weight upper mean less than 1/3. To prove the lower inclination bound, suppose γ≤20°. Label 3 is reached by two steps from 1, so its normalized projection along the six-degree probe at label 4 is bounded by sec(6°)F(3,154°)/n. The already proved inequality n>(23/25)cosγ bounds this value from above. Even loading label 3 to its full 10/27 cap then cannot make up the clipped-mean deficit.
