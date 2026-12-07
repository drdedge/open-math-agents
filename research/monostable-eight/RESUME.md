# Eight-face monostable polyhedron checkpoint

The face-count interval is \([8,14]\). The exact replay excludes 114 of the 115 rooted blocker tree shapes. The only remaining shape is \((0,0,1,3,4,5,6)\), with height six. For its normalized Gram matrix \(X\), choose the first \(j\) with \(X_{00}+3X_{0j}\le0\). Only \(j=5\) and \(j=6\) remain. An exact support certificate also shows that face 0 or 1 must have centroid asymmetry above \(11/4\).

[Proof and formulation notes](monostable/README.md) · [Left to Solve problem](https://lefttosolve.com/physics/p/fewest-faces-homogeneous-monostable-polyhedron)

## Replay the settled cases

Run the commands from this directory with Python 3.12 or later. They use the standard library.

```sh
python -I monostable/check_trees.py
python -B monostable/separation_check.py
python -B monostable/root_gap_check.py
python -B monostable/asymmetry_check.py
python -I monostable/lifted_gram_check.py
python -B monostable/height_six_partial_check.py
python -B monostable/height_six_support_check.py
python -B monostable/slack_moment_check.py
```

The principal lifted replay uses 2,638 integer terms for height five and 97,699 for height seven. An independent derivation for the critical height-seven alternatives is preserved alongside it. [Independent replay](astra_analytic_h7/README.md)

## Continue the height-six search

Reuse the mass and slack moment Gram lift. In case \(j=5\), add the opposite root support inequalities for \(k<5\). In case \(j=6\), add them for \(k<6\). Use the support of \(-a_1/3\) in the direction \(w=a_0+a_1+a_3+a_4+a_5+a_6+a_7\). Choose a minimizer \(k\) of \(w\cdot a_k\) among the eight labels. The secondary verifier excludes all choices of \(k\) except 2 in both root cases, so the remaining branches are \((j,k)=(5,2)\) and \((6,2)\). The minimizing-label comparisons belong in each branch. A separate split on the high-asymmetry face uses the tightened variance of slack 0 or 1.

The `monostable-frontier` directory contains numerical generators and saved scalar mean-slack search trees. The Python search was tested with NumPy 2.3.5, SciPy 1.17.0 and Clarabel 0.11.1. Use a writable copy of this directory for solver output. The existing mean-slack checkpoints use only the root support branch, so their closed nodes remain valid when the secondary branch constraints are added separately.

```sh
python -m pip install numpy==2.3.5 scipy==1.17.0 clarabel==0.11.1
cd monostable-frontier
OPENBLAS_NUM_THREADS=1 python -B mean_dfs.py 5 0 f01 60
OPENBLAS_NUM_THREADS=1 python -B mean_dfs.py 5 1 f01 60
OPENBLAS_NUM_THREADS=1 python -B mean_dfs.py 6 0 f01 60
OPENBLAS_NUM_THREADS=1 python -B mean_dfs.py 6 1 f01 60
```

The first argument is the root support label, the second is the hypothesized high-asymmetry face, and the last is the number of fresh solver nodes in the run. The argmin model handles the more focused root and secondary constraints.

```sh
ASTRA_ANCESTORS='[[0,5]]' ASTRA_SUPPORT='[1,[1,1,0,1,1,1,1,1]]' \
  OPENBLAS_NUM_THREADS=1 python -B argmin.py 108 f012 2
ASTRA_ANCESTORS='[[0,6]]' ASTRA_SUPPORT='[1,[1,1,0,1,1,1,1,1]]' \
  OPENBLAS_NUM_THREADS=1 python -B argmin.py 108 f012 2
```

[Opposite-vertex numerical models](astra_analytic_h6/README.md)

Treat feasibility in the numerical moment relaxation as an open branch. An exact dual and a coverage check are required to close the tree. The research checkpoint belongs on a local branch until the interval improves.
