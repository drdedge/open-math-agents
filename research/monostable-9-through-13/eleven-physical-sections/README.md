# Physical section exclusions for all 104 archived eleven-source controls

The eleven-source archive contains 104 planar configurations that satisfy all eleven capped opposite-source equations simultaneously. Every one of these configurations is impossible as a two-dimensional projection of the normals of an eleven-facet uniform polytope centered at its volume centroid. For 99 of the controls, the exclusion holds throughout intervals of radius **1/10000 in two normalized Gram rows**. For trees 1072, 1076, 1077, 1119 and 1120 the certificate establishes the exclusion at the exact projection. Other normal configurations on these tree shapes remain open. [Source configurations](../eleven-source-witnesses/REPLAY.txt)

Run `python -IBS replay.py` from this directory. The standard-library checker calls the source archive's verifier, reconstructs the rational coordinates in their original labeling, checks that the proof keys match all 104 successful controls, and verifies each integer linear certificate.

## Which Gram rows the intervals constrain

Write the normal inequalities as aᵢ·x ≤ 1, and choose length units so the root normal has squared norm one. Let Gᵢⱼ = aᵢ·aⱼ. Each planar reference configuration V has V₀=(1,0). Choose a pivot t that maximizes |Vₜ₂|/(1+|Vₜ₁|), breaking ties by lowest label among 1 through 10. Write Vₜ=(a,b). The excluded interval of radius ρ is

    |G₀ₖ − V₀·Vₖ| ≤ ρ,      |Gₜₖ − Vₜ·Vₖ| ≤ ρ       for every k.

The proof uses the section parameterization y ↦ y₁a₀+y₂(aₜ−a a₀)/b. Each physical normal restricts to coordinates (G₀ₖ,(Gₜₖ−aG₀ₖ)/b), within e₁=ρ and e₂=(1+|a|)ρ/|b| of Vₖ. The other Gram rows can vary freely subject to the physical hypotheses. The same computations apply directly to any actual planar projection in the coordinate-error box around V. In particular the five zero-radius certificates apply with arbitrary orthogonal components of the normals.

## Section vertices with repeated nominal normal coordinates

On two reference lines defined by p and q, set d=det(p,q) and y=((q₂−p₂)/d,(p₁−q₁)/d). Under the allowed perturbations, d changes by at most

    Δ = e₁(|p₂|+|q₂|)+e₂(|p₁|+|q₁|)+2e₁e₂.

Use only pairs with |d|>Δ. The intersection coordinate errors are at most (2e₂+|y₁|Δ)/(|d|−Δ) and (2e₁+|y₂|Δ)/(|d|−Δ). Consequently each affine facet slack at the intersection has an explicit rational enclosure. [Interval construction for distinct vertices](../ten-physical-mass/strict/README.md)

When several labels have the same reference q, their actual lines can split. Fix the actual line for label i with nominal coordinate p. All the corresponding q inequalities bound its line parameter in the same direction because all the perturbed determinants with i have the sign of d. Take the tightest of these bounds. At this point one member of the q group attains equality, and all the other group inequalities hold. Every possible intersection giving the tightest bound has the same nominal y and the same error bounds. If all labels outside the group and i have nonnegative lower slack bounds, this point belongs to facet i in the central section. The verifier sets the slack of i to zero and sets the slack of j with coordinate q to zero only when j is the group's unique member. All other slacks retain their interval bounds.

## Physical weights and exact contradiction

Let Hₖ be the volume fraction of the cone from the centroid to facet k. Let μₕₖ=Hₖ times the average of sₕ(x)=1−aₕ·x on that facet. These nonnegative quantities satisfy ΣHₖ=1, ΣHₖaₖ=0, Hₖ≤1/4, Σₖμₕₖ=1, Σₖμₕₖaₖ=−aₕ/3, μₕₕ=0 and μₕₖ≤min(4Hₖ,10/27). For every point y of facet k the planar facet-centroid inequality applied to sₕ and 4−sₕ gives Hₖsₕ(y) ≤ 3μₕₖ ≤ Hₖ(8+sₕ(y)). Different section points may supply the strongest lower and upper bounds. [Physical weights and section inequality](../ten-physical-mass/README.md) · [Facet cap](../twelve-centroid/facet-cap.md)

The checker imposes the projected mean equations in both directions. It enlarges each coefficient by its error bound and lowers each right side by its error bound, using nonnegativity of all the weights. For each sample the supplied positive integer multipliers combine the resulting inequalities into a row c·z≥r, with r greater than the sum of the positive coefficients of c. Every mass variable z lies in [0,1], proving the contradiction.
