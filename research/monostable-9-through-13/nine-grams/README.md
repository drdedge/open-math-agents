# Nine-face blocker trees

The factor-three polar inclusion and shortest blocker inequalities allow exactly 24 of the 286 rooted nine-vertex tree shapes. Integer certificates exclude the other 262, including every shape of height at most three and all but one of height four. Every surviving tree occurs for a genuine nine-facet solid with one stable face about a designated interior point. The uniform-volume centroids of these particular solids give between four and nine stable faces. The nine-face question for homogeneous solids remains open.

| Height | Rooted shapes | Excluded | Realized about a designated origin |
|---|---:|---:|---:|
| 1 | 1 | 1 | 0 |
| 2 | 21 | 21 | 0 |
| 3 | 76 | 76 | 0 |
| 4 | 93 | 92 | 1 |
| 5 | 61 | 54 | 7 |
| 6 | 26 | 18 | 8 |
| 7 | 7 | 0 | 7 |
| 8 | 1 | 0 | 1 |

Run these standard-library verifiers in this directory with Python 3.11 or later.

```sh
python verify.py
python verify_full.py
```

The first reads `nine.json.gz` and checks 5,886 positive definite integer matrices by fraction-free symmetric elimination. The second reads `full_dimensional.json` and `three_dimensional.json`. It verifies strict support inclusion, the designated shortest blocker trees, the presence of all nine facets and the stable faces about the recomputed uniform-volume centroids. It checks that the two families partition the independently generated rooted shapes. An additional 23 planar witnesses are in `witnesses.json`, checked by `verify_witnesses.py`.

## Necessary conditions

Write the centered primal polyhedron as the intersection of the halfspaces (a_i\cdot x\le1). Its polar is (K=\operatorname{conv}(a_i)). For a volume centroid in three dimensions, centroid asymmetry gives (-K/3\subseteq K). Face (i) is unstable at the origin when (a_i\cdot(a_j-a_i)>0) for some (j). The blocking normal has strictly larger norm. With one stable face, choose shortest blocker paths to it and choose a maximum-dot-product parent in the preceding depth layer. A shallower-than-parent vertex cannot block the child. These comparisons are linear inequalities in the nonzero Gram matrix (X_{ij}=a_i\cdot a_j). The exclusion checker uses their weak forms.

Given (w=\sum c_l a_l), inclusion implies some (j) has (w\cdot(a_i+3a_j)\le0). All possible (j) are checked. Where marked, (j) minimizes (w\cdot a_j), yielding additional linear comparisons. For 255 shapes these branches yield ordinary Gram certificates. At an ordinary leaf the checker verifies that the negative weighted sum of its required matrices is positive definite. Every weight is a nonnegative integer. Pairing this sum with (X\succeq0) gives the contradiction.

Seven shapes also use a barycentric lift. For every tested (i), choose (\lambda_{ik}\ge0) with (\sum_k\lambda_{ik}=1) and (3\sum_k\lambda_{ik}a_k=-a_i). For every (k), let (Y_{ik}=\lambda_{ik}X). These matrices are positive semidefinite and obey every homogeneous Gram inequality of the branch. They satisfy
\[
\sum_kY_{ik}=X,\qquad 3\sum_k(Y_{ik})_{ak}=-X_{ai}\quad (0\le a<9).
\]
Distinct tested indices share (X). The checker multiplies these identities by signed integers and the Gram inequalities by nonnegative integers. It verifies that the negative resulting coefficient matrix in every block is positive definite. The unscaled physical block is nonzero, so the combined inequality is impossible. Every barycentric leaf in the certificate allows every coefficient index (k). No omitted-index or further volume-moment assumption enters the 262 exclusions.

## Full-dimensional witnesses

The listed integer triples are polar normals in physical coordinates. A common positive scaling is immaterial. For each supporting plane of their convex hull, the verifier checks that the origin and every point (-a_i/3) lie strictly on its inner side. Enumerating supporting triples gives the dual vertices, and active facets determine the dual edges. Coning a triangle fan on each facet to the origin yields the exact volume centroid (g). After translating to (g), the physical normals become (a_i/(1-a_i\cdot g)). The verifier obtains four stables for four models, five for five models, six for three models, seven for six models, eight for four models and nine for two models.

Twenty-three witnesses were obtained by giving planar realizations small third coordinates. The exceptional tree has parents ((0,1,1,2,3,4,6,7)). It starts from the prior eight-face height-five polar model, moves its first two children onto the circle with diameter from the origin to the root, then separates a duplicate root in the third direction and adjusts the two child radii. The integer result is given directly. All nine-dimensional Gram exclusions and three-dimensional realizations replay independently of the numerical search software.

The separate `width_witness.json` realizes the two length-four arms and the section-width test simultaneously. With the root normal normalized to unit length, the horizontal section at height (101/148) contains the centered disk of radius (13/10), so all its directional widths exceed (13/5). For a normalized normal with root component (x) and squared transverse norm (s), the checker verifies (1-101x/148>0) and ((1-101x/148)^2>(169/100)s). The solid has nine stable faces at its volume centroid. Run `python verify_width.py` for the exact check.
