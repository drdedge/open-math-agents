# Projective and affine deformations of strict polar seeds

Run `python -I -B replay.py` with standard Python. The replay verifies a rational 13-facet bistable control and nine robust exclusions for arbitrary height lifts of approximately duplicated strict planar labels. The integer inputs in caps come from the exposed rank-three witnesses in ten-gram-supports/space-data.

## Actual controls

orbit.py makes variants with 10–13 exposed polar vertices by stacking points beyond hull triangles or splitting individual vertices. Every intermediate vertex set has the requested number of exposed vertices. Translation of the polar hull by v induces the projective map x↦x/(1+v·x) in the primal solid. We require the denominator positive throughout. The code integrates this body's volume and first moment over its moving tetrahedra, then independently fits a positive-definite metric. The tree margin is a numerical search objective. The separate exact test starts from integer foot vectors, reconstructs every vertex from plane triples, and computes the actual homogeneous volume centroid by signed boundary integration (the stored control contains the origin, so all face pyramids are positive).

Of 180 projective/metric runs, 41 had 13 exposed facets, exactly two stable faces, and a positive angular blocker on every remaining face above 10⁻⁶. The rational control in bistable.json descended from strict seed 341, trial 28. Its actual stable faces are 1 and 7. The weaker stable foot's best angular score lies in [−0.019345361,−0.019345360]; every face other than these two has a positive score at least 0.013349248. Face 1's nearest rival is face 2, and face 2 is already blocked by 1. Switching this pair alone would move the second stable face. The directed continuation search therefore targets a blocker with a path to the retained stable face. heights.py also ran 630 attempts at moving hidden heights toward true centroid zero; some trials lost facets, which are identified in the diagnostic records.

## Centered-section test independent of label multiplicity

Let v₀,…,v₉ be one stored set of planar projections. First suppose every projected polar generator is exactly one v_k, and all ten clusters are represented. Let Q be the resulting primal body containing the origin. This intermediate argument allows its volume centroid c to differ from zero. Pick one polar generator a_h above each v_h, even if its supporting inequality is redundant. Write s_h(x)=1−a_h·x. For each genuine facet l with polar normal a_l, let λ_l=area(F_l)/(3|a_l|Vol Q). It equals the fraction of volume coned to that facet from the origin. Define λ_k by summing these fractions over cluster k. Define μ_hk=Σ_{l in k}λ_l E_{F_l}s_h. The divergence theorem applied respectively to x, a constant vector, x s_h, and e_j s_h gives

    Σλ=1,    Σλ_k v_k=0,
    Σμ_hk=1−4(a_h·c)/3,    Σμ_hk v_k=−v_h/3.

Projecting introduces no unknown height. If |a_h·c|≤η, the nonnegative affine slack has maximum at most four times its volume mean, hence is bounded above by 4(1+η). This mean inequality follows from the homothetic superlevel sets of a nonnegative affine function on a three-dimensional body. Consequently 0≤μ_hk≤4(1+η)λ_k.

The central section is the polygon v_k·x≤1. At any vertex x where equality holds for label k, the corresponding point in the central plane belongs to every genuine facet whose polar normal projects to v_k. On a planar convex facet, a nonnegative affine function has maximum at most three times its mean by the same homothety argument. Apply this to s_h and 4(1+η)−s_h and sum over the cluster. Thus

    λ_k max_x(1−v_h·x) ≤ 3μ_hk ≤ λ_k [8(1+η)+min_x(1−v_h·x)].

The extrema only use exact pairwise section intersections satisfying every input halfplane. There is no cut if no central section point lies on that supporting plane. The rational duals apply to these grouped inequalities. The formal multiplicity 100 in the row constructor imposes only the slack bounds λ_k≤25 and μ_hk≤990/27 or larger; each is automatic from normalization and the independently established η<1. No upper bound on cluster sizes or self-zero is used.

## Explicit robust projection boxes

Suppose an arbitrary polyhedron P has true volume centroid zero and projected polar generators within coordinatewise δ of the assigned labels. The only assumptions on assignments are that all generators have a label and all ten labels occur. Let D=P° be its polar. Its centroid symmetry satisfies −D⊂3D, by polarizing the standard centroid inclusion −P⊂3P. A linear shear on polar height, followed by vertical scaling, keeps all projections fixed. Choose two generators of independent projected directions and shear their heights to zero. Normalize the largest absolute residual height to one. There is a nonzero residual since D is full-dimensional. Every polar generator then has squared norm at most

    M²=max_k[(|v_kx|+δ)²+(|v_ky|+δ)²+1].

The determinant of the two chosen generators and the generator with height ±1 has absolute value at least

    d=max_{i,j} {|det(v_i,v_j)|−δ(|v_ix|+|v_iy|+|v_jx|+|v_jy|)−2δ²}.

This follows by choosing the maximizing projected pair before the shear. Expanding any unit vector in the reciprocal basis of the three generators gives max_i |u·a_i|≥d/(3M²): each cross product in the expansion has norm at most M². Since −D⊂3D, the support function of D is at least r=d/(9M²) in every unit direction. Thus D contains the origin ball of radius r.

Snap the projected generators to their labels while keeping their normalized heights unchanged, obtaining D₀. Every generator moves by at most 2δ in Euclidean norm. Support functions then give (1−ε)D⊂D₀⊂(1+ε)D, ε=2δ/r. Put Q=D₀°, a=1/(1+ε), b=1/(1−ε), so aP⊂Q⊂bP. For any generator q of D₀, |q·x|≤3(1+ε)b throughout bP by the polar containment and centroid symmetry. The integral of q·x over aP is zero. Bounding the contribution of Q outside aP and dividing by its volume gives

    |q·centroid(Q)| ≤ η = 3(1+ε)b[(b/a)³−1].

The snapped-coordinate grouped LP therefore applies to Q with this explicit η. The checker perturbs both mass-sum equality rows and the global and sectional upper bounds, then combines them with integer nonnegative dual coefficients. For residual bounding λ_k∈[0,1] and μ_hk∈[0,1+4η/3]. Each stored contradiction is strictly positive in rational arithmetic. The proven δ ranges from 1/50,000 to 1/10,000. Orthogonal heights and the number of generators above each cluster are unrestricted. The theorem applies equally after any fixed invertible linear change of coordinates in the projection plane, transporting the coordinate boxes along with their centers. Each strict example can still be a valid centered model after adding projections outside its exclusion neighborhood; neither monostability nor the blocker tree was assumed in the nonexistence proof.
