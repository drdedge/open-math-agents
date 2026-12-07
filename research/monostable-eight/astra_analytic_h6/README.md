# Experiments on the remaining height-six tree

These search programs require NumPy, SciPy and Clarabel. The examples below use high-asymmetry face 0, an opposite vertex incident to faces 5, 6 and 7, and face 7 as the incident face with the sharper mixed bound. The computed semidefinite relaxations still admit candidate points in this case. The programs do not certify a new lower bound.

```sh
OPENBLAS_NUM_THREADS=1 python -B cone_moments.py 108 f01 0 7 6 5 -1
OPENBLAS_NUM_THREADS=1 python -B cone_facet_means.py 108 f01 0 7 6 5 -1
OPENBLAS_NUM_THREADS=1 python -B apex_moments.py 108 f0 0 -1 5 6 7
```

Let $v$ be a vertex opposite the supporting normal $a$, with $a\cdot v=-r$, $r>11/4$. Write $B$ for the three normals at $v$. There are nonnegative $t_b$ with $-a=\sum_{b\in B}t_b b$ and $r=\sum t_b$. In particular $s_a+\sum t_b s_b=1+r$ throughout the solid. Area-averaging after multiplication by another slack gives an exact identity linking mixed facet moments. The cone programs use these identities, product bounds, and the normal-cone equation dotted with every physical normal. The cone moment program also imposes linear identities for lifted products of each coefficient $t_b$ and the corresponding facet moments.

In the apex moment program $Z_{k,ij}=s_k(v) U_{k,ij}$. Thus $Z$ and $4U-Z$ inherit the local nonnegative inequalities in the original moments. Divergence determines their total masses. In particular $\sum_k Z_{k,0a}=3-r<1/4$. The facet labels in the program use a constant slot numbered zero.

Each program writes candidate diagnostics or a dual to files prefixed with its original experiment name under `/tmp`. An output marked feasible refers to the relaxation. Any newly produced dual needs a separate exact checker for this experiment's extra forms.
