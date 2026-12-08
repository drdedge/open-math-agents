# Affine-thickness wedges and the weighted radial centroid

Write Q for a convex polygon in the plane normal to the parallel side edges. In coordinates with the volume centroid at zero, the two cap planes have equations z=b·q±f(q), where f(q)=h+c·q is positive on Q. Constant vertical-fiber midpoint offset vanishes because the horizontal centroid is zero and the full vertical centroid is the average of the fiber midpoint. Uniform volume centering in the plane is exactly ∫_Q q f(q) dq=0. If the base starts with its ordinary area centroid at zero and density h+c·q, its new centroid is Σc/h, where Σ is its uniform area covariance.

Let u(θ)=(cos θ,sin θ) and r(θ)>0 be the polar radius about the weighted center. Integrating each ray gives

    0 = ∫ u(θ) [h r(θ)³/3 + (c·u(θ))r(θ)⁴/4] dθ.

Thus the radial function R(θ)=r(θ)[1+3(c·u(θ))r(θ)/(4h)]^(1/3) defines a star-shaped region whose ordinary area centroid is zero. The factor inside the power is greater than 1/4 by strict positivity of f. The planar radial-moment lemma applies to R whenever its contour has isolated extrema with no constant arcs. Minima of R generally move away from perpendicular feet on edges of Q.

Equivalently each angular shell I_t={θ:r(θ)>t} contributes t² times

    h ∫_{I_t}u dθ + t (∫_{I_t}uuᵀ dθ)c.

For an arc centered at direction e with angular half-length δ, the matrix in parentheses has eigenvalues δ+sin(2δ)/2 along e and δ−sin(2δ)/2 perpendicular to e. Even a full-circle shell has a nonzero dipole contribution tπc. This prevents the unweighted open-semicircle proof from transferring directly.

For σ=±1, write vσ=b+σc. The orthogonal foot on cap σ projects to qσ=−σh vσ/(1+|vσ|²). The cap is stable precisely when qσ lies in the interior of Q. For each side over a base edge with planar foot p, stability requires p in the open edge and |b·p|<h+c·p.

## Symmetric caps

For the family P_L={(q,z): q∈Q, |z|≤L f(q)}, with nonconstant positive affine f, the number of stable side faces is exactly the number of stable edges measured from Q's f-weighted area centroid. Every side foot has z=0. The two cap feet have the same planar projection and tend as L→∞ to the nearest point of the line f=0 to the weighted centroid. This point lies outside the compact base, so both caps are strictly unstable for all sufficiently large L.

The standard-library checker exact19.py gives a rational 19-facet example with exactly one stable face. Its base consists of the listed nine upper points and their reflections in y=0. The two caps are z=±100(1591−x), and direct polynomial integration gives the x-centroid −919120674507/36948437824. All seventeen planar side-foot tests and both cap-foot inequalities are strict. A universal lower bound of two stable faces for all prisms cut by two nonparallel planes therefore fails.
