# A common lower mass for three physical source rows

On every homogeneous convex polyhedron, any three physical facet-source rows M₁,M₂,M₃ have common mass

    Σⱼ min(M₁ⱼ,M₂ⱼ,M₃ⱼ) ≥ 1/9.

The constant is sharp already among nine-facet polyhedra. Here hⱼ is the volume fraction of the pyramid joining the volume centroid to facet j, and Mᵢⱼ=hⱼ fᵢ(cⱼ), where cⱼ is the area centroid of that facet. Each fᵢ may be any nonnegative affine function of volume mean one, including a normalized facet slack. Equivalently, for every partition of all labels into J₁,J₂,J₃ the sum of the entries chosen from row i on Jᵢ is at least 1/9. This formulation is linear in the entries. Taking each label in a row minimizing its column proves the converse.

## Mean of the minimum in the interior

Let ν be a compactly supported log-concave probability measure, K its convex support, and let k nonnegative affine functions f₁,…,fₖ have the same ν-mean m. Then

    Eν minᵢ fᵢ ≥ m / min(k,dim(K)+1).

We give the details because this directly recovers the two-source volume inequality and also treats three sources. Work in the affine hull of K throughout.

**Dilation about the centroid.** If ν has dimension r>0, density p and centroid o, then for 0<α<1,

    ν(o+α(K−o)) ≥ αʳ.

The centroid lies in the relative interior. Use a log-concave version of p, which is positive there. Change variables in the dilated set. Log-concavity and Jensen's inequality yield

    α^(−r) ν(o+α(K−o))
      ≥ p(o)^(1−α) ∫ p(x)^α dx
      = p(o)^(1−α) Eν exp(−(1−α) log p(X))
      ≥ exp((1−α)(log p(o)−Eν log p(X))) ≥ 1.

The integral is over the support. A compactly supported log-concave density in its affine hull is bounded, so p log p is integrable. Jensen for the concave log density gives the last comparison. Each fᵢ(o)=m, and fᵢ≥0 on K. Thus the dilated set is contained in {min fᵢ≥(1−α)m}. Integrating over α proves Eν minᵢ fᵢ≥m/(r+1). For a point-supported measure Eν minᵢ fᵢ=m.

**Reducing the dimension.** To prove the bound m/k when r≥k, suppose there is a strict violation. Put b=min fᵢ−(Σ fᵢ)/k², so Eν b<0. Choose C large enough on the original compact set to make each fᵢ−f₁+C positive. The ham sandwich theorem bisects the k measures given by ν itself and densities fᵢ−f₁+C with respect to ν for i=2,…,k. All are absolutely continuous in the current affine hull when its dimension is at least k. If r>k one can apply the theorem after projection onto any k-dimensional linear subspace. Both halves still have equal source means. Keep one whose conditional b-mean is at most its previous value and repeat the bisection.

The nested compact convex sets have ν-mass tending to zero. Their intersection has smaller dimension since the density is positive in the relative interior of the support. A weak limit of a subsequence of the conditional measures is supported there. Restrictions to convex sets and weak limits preserve log-concavity. The finite affine functions and b are continuous, so the limit preserves the mean equalities and the initial strictly negative upper bound on E b. Repeat in its affine hull until r≤k−1. At that stage the dilation bound contradicts E b<0, including the case of a point. This proves the claimed inequality. The case k=1 is immediate.

## Passing to facet rows

For uniform volume in dimension d put the centroid at zero and take m=1. Draw a boundary point Y by choosing a facet with probability hⱼ and sampling its area uniformly. Independently choose R with density d r^(d−1) on [0,1]. Cone integration makes RY uniform in the body. For each sample

    minᵢ fᵢ(RY)=1−R+R minᵢ fᵢ(Y).

Concavity of the minimum gives minᵢ fᵢ(cⱼ)≥meanⱼ minᵢ fᵢ. Hence the common boundary mass is at least

    max(0, (d+1−k)/(dk)).

For d=3, k=2 this is the common mass 1/3 equivalent to the [sharp pairwise total-variation bound](PAIR-VARIATION.md). For k=3 it gives 1/9.

## Nine-facet bodies approaching the bound

Take the planar triangle with vertices (0,0), (3,0), (0,3). Its three affine side slacks are x, y and 3−x−y. Their sum is three and their mean at the triangular centroid is one. Form the body above this triangle with vertical interval

    |z| ≤ 1+ε min(x,y,3−x−y),       ε>0.

There are three vertical rectangular sides, three upper triangular facets and three lower triangular facets. Permuting the triangle vertices preserves volume as well as the body, and reflecting z preserves the body. The volume centroid is therefore (1,1,0). The three given slacks are genuine normalized facet sources. On every roof triangle one fixed slack is minimal, with values 0,0,1 at its vertices, so its mean is 1/3. The common row weight on the vertical sides vanishes.

Write A for the triangle area. The volume is 2A(1+ε/3), by integrating the piecewise affine minimum over the three planar triangles. The six roof cones with apex at the centroid have total volume 2A(1+ε)/3: the sum of their projected areas is 2A and their supporting planes have vertical intercept distance 1+ε at the centroid. Thus the common row mass is (1+ε)/[3(3+ε)]. It tends to 1/9 as ε tends to zero through positive rational values.

Run `python -IBS common_mass.py` for exact polytope and mass checks on the rational family and every three-source choice in fifteen ten-facet controls.

## Separation from individual and pairwise restrictions

The asymmetric nine-facet roof in `common_separation.py` uses upper slope 1/100 and lower slope 1/20. Keeping its true polar normals and cone weights, the checker moves the assigned facet means in their own planes. This assignment still satisfies all capped source barycenter equations, stationarity, the two-step rank-four identity, every individual [subset-mass inequality](SUBSET-MASSES.md), and every pair-overlap inequality. The minimum pair overlap is 4068077/7344720. Nevertheless the three vertical sources have common mass 395717/3672360 < 1/9. Thus the new restriction adds information to those global conditions. The altered means violate a local vertex bound on an upper triangle. They serve as an algebraic comparison rather than a physical polyhedron.
