# Eight-face monostable polyhedron checkpoint

The complete exact replay certifies \(9\le F_{\min}\le14\). It excludes all 115 eight-label rooted blocker tree shapes. The seven-label proof also excludes smaller solids by padding with repeated copies of the root. The two last height-six branches are closed by exact lifted duals that use moments from seven primal ray points. The result is ready for offline review. The submission archive still needs to fit the site's evidence file limits.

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
python -B monostable/height_six_ray_check.py
python -B monostable/slack_moment_check.py
```

Run `python -B monostable/verify_bound.py` for the complete lower-bound coverage audit and the exact interval output. The [standalone submission](submission/README.md) also replays all cases with `python -I submission/run.py`. It uses one direct lifted certificate per final tree and fits within the site's file limits.

The principal lifted replay uses 2,638 integer terms for height five and 97,699 for height seven. An independent derivation for the critical height-seven alternatives is preserved alongside it. [Independent replay](astra_analytic_h7/README.md)

## Reproduce the height-six search

Reuse the mass and slack moment Gram lift. In case \(j=5\), add the opposite root support inequalities for \(k<5\). In case \(j=6\), add them for \(k<6\). Use the support of \(-a_1/3\) in the direction \(w=a_0+a_1+a_3+a_4+a_5+a_6+a_7\). Choose a minimizer \(k\) of \(w\cdot a_k\) among the eight labels. The secondary verifier excludes all choices of \(k\) except 2 in both root cases. The ray verifier closes \((j,k)=(5,2)\) and \((6,2)\). The minimizing-label comparisons belong in each branch. The saved exploratory search also used separate tightened variances at face 0 or face 1.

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

The saved numerical frontier records the search before the final ray refinement. Use the exact replay to review the final result. The checkpoint is local and includes the full, uncompressed-in-memory certificates needed for offline verification.
