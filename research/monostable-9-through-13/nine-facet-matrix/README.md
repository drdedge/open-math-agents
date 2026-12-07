# A quadratic identity for homogeneous facet moments

Put the uniform volume centroid at zero and write the solid as a_i·x ≤ 1. Let w_k be the volume fraction of the cone to facet k and y_k the area centroid of that facet. Put H_k=3w_k and S_{ki}=H_k(1−a_i·y_k). Cone integration gives ∑H=3 and ∑_k S_{ki}=3. The divergence theorem gives ∑_k S_{ki}a_k=−a_i. It follows that, for any x, ∑_k S_{ki}(1−a_k·x)=3+a_i·x. Taking x=y_j and multiplying by H_j proves the exact matrix identity

    S² + S = 4 H 1ᵀ.

In particular ∑_k S_{jk}S_{kj}=4H_j at each facet. The column-stochastic matrix S/3 has stationary distribution H/3 since ∑_k H_k a_k=0. These identities can use information lost by a relaxation that permits the Gram matrix and the facet weights to vary independently.

Run `python -B replay.py` to recompute all 81 entries for a genuine nine-face rational polyhedron and for one exact rational point in the all-diagonal-slack relaxation. Every physical residual is zero. The relaxed point violates every entry, with the largest absolute residual between 0.182 and 0.183. This is a diagnostic for one point.

A family of linear necessary consequences follows from 0≤S_{ki}≤41/20. Indeed, letting T be the local second-moment column, Cauchy gives ∑S²/H≤∑T≤6. Isolating one row and using Cauchy on the rest yields S≤H+√(H(3−H)); the cone cap H≤3/4 gives the rational bound. For any subset J of rows, any selected set K of slack labels and any i,

    4H(J) − S(J,i) ≤ (41/20)∑_{k∈K}S(J,k) + 3(3−∑_{k∈K}S_{ki}).

This bounds each product S_{ki} S(J,k) either using S_{ki}≤41/20 or S(J,k)≤3. The nonnegative difference can multiply any Gram inequality or a positive semidefinite Gram block. The numerical screening tool checks all row subsets and available column subsets. With the stated uniform bound, these necessary inequalities admitted the tested three-slack points for trees 145 and 205. The exact nonlinear identity is stronger.
