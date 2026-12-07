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
python -B monostable/slack_moment_check.py
```

The principal lifted replay uses 2,638 integer terms for height five and 97,699 for height seven. An independent derivation for the critical height-seven alternatives is preserved alongside it. [Independent replay](astra_analytic_h7/README.md)

## Continue the height-six search

Reuse the mass and slack moment Gram lift. In case \(j=5\), add the opposite root support inequalities for \(k<5\). In case \(j=6\), add them for \(k<6\). For an adaptive cut on another support direction, choosing an actual minimizing label gives seven additional Gram ordering inequalities in each of eight exhaustive alternatives. Consider a separate binary split on face 0 or face 1 for the high-asymmetry moment constraints.

Treat feasibility in the numerical moment relaxation as an open branch. An exact dual and a coverage check are required to close the tree. The research checkpoint belongs on a local branch until the interval improves.
