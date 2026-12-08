# A volume-centroid bound on total source mass over a set of facets

Let P be a homogeneous convex polyhedron of positive volume with its centroid at the origin. For each facet i let hᵢ be the fraction of volume in its pyramid with apex zero. Use an affine f≥0 on P with f(0)=1. Define Mᵢ=hᵢ meanᵢ f, with uniform area on each facet. These are the entries of the physical source row when f(x)=1−aₖ·x for a normalized facet normal aₖ. For every subset I of facets,

    T = Σᵢ∈I hᵢ,        M = Σᵢ∈I Mᵢ,
    1−B(1−T) ≤ M ≤ B(T),        B(T)=5T−4T^(4/3).

In particular the total variation distance between the mass row (Mᵢ) and the cone masses (hᵢ) is at most **27/64**. The inequalities apply to arbitrary combinatorial types of convex polyhedron.

## Proof

Let X be uniform in P and L=max f. The centroid normalization gives E f(X)=1. A vertex of maximum value can serve as a common apex for a tetrahedral subdivision, with each opposite facet triangulated. Each tetrahedron has average f≥L/4, so L≤4. For nonconstant f the tail H(t)=Pr(f(X)≥t) has concave cube root on [0,L] by Brunn–Minkowski applied to the superlevel sets. Its cube root starts at 1. Hence H(t)−(1−t/4)³ changes sign at most once from positive to negative on [0,4], extending H by zero past L. Indeed the superlevel at zero of the concave difference of the cube root and the affine comparison is an initial interval on [0,L]. The two tails integrate to 1, so their integrals from any t to 4 are ordered. This is the same tail comparison used in the [facet second moment bound](../ten-physical-roots/derivations/moments.md). It yields

    E[(f(X)−t)₊] ≤ (1−t/4)⁴,        0≤t≤4.

Any measurable D of volume fraction T therefore satisfies E[1_D f(X)]≤tT+(1−t/4)⁴. Substitution of t=4(1−T^(1/3)) gives 4T−3T^(4/3). The same estimate holds immediately for constant f. Now choose D to be the union of the pyramids on the facets in I. Integration along each ray from zero gives E[1_D f(X)]=(T+3M)/4. The bound for M follows, and the complementary subset gives its lower bound since the entire row sums to one. The corresponding planar argument gives the [joint polygon edge weights](../pyramidal/SUBSET-ATOMS.md).

For 0≤z≤1, concavity gives the rational tangent bounds

    Σᵢ∈I [Mᵢ − (5−16z/3) hᵢ] ≤ 4z⁴/3.

At z=3/4 the coefficient of hᵢ is one and the right side is 27/64. Taking exactly the positive entries of Mᵢ−hᵢ proves the total variation claim. All subset bounds can be checked by sorting labels by Mᵢ/hᵢ in decreasing order. For a fixed T, the maximum possible sum over fractional selections of the facets uses a prefix plus a fraction of the next facet. Its graph is linear between successive prefixes. Since B is concave, checking the prefixes suffices.

## Exact comparison with first-moment constraints

The perturbed ten-face prism used for the [row comparison](README.md) retains its true cone masses. It satisfies the simplex constraints, all capped source barycenter equations, stationarity and the physical two-step matrix identity. For the top source the genuine row has total variation 1/6, while the altered row has 523/1194>27/64. This distinguishes the subset bound from those first-moment conditions. That example already violates other known facet restrictions. The calculation gives no whole blocker-tree exclusion by itself.

Run `python -IBS subset_masses.py` for an exact check on 150 physical source rows of 15 ten-face controls and the perturbed prism.

## The constant 27/64 is best possible even with seven facets

Use a triangle centered at zero in its plane and choose a vertical height z between 0 and 1. The section is a copy of the triangle with scale r(z). Let r be linear between the three data (0,1), (1/4,3/4+ε), (1,0). For rational 0<ε<1/4 and a rational triangle these are rational seven-facet bodies. The slopes strictly decrease at the middle section. Thus each section edge creates a lower trapezoid and an upper triangle, in addition to the one base facet. If g is the vertical volume centroid, the base source is f=z/g. As ε tends to zero the bodies approach the straight pyramid with g=1/4.

Take I to be the three upper triangular facets. On every one the area mean of z is exactly (1+2/4)/3=1/2. Each centered cone volume varies continuously with ε, since its signed tetrahedral volume has continuous vertices. In the limit the union of these three cones is the pyramid above the plane z=1/4. Their common apex is the centroid on that plane. Its volume fraction is (3/4)³=27/64. Thus M−T=T(1/(2g)−1) tends to 27/64. This lower bound for total variation together with the universal upper bound proves sharpness. The limiting straight pyramid merges the coplanar lateral facets, so the argument concerns a supremum over genuine seven-facet bodies.

The rational replay computes volume, volume centroid, and the upper cones from oriented tetrahedra at four ε values. At ε=1/10000 it already gives a variation lower bound greater than 0.4218.
