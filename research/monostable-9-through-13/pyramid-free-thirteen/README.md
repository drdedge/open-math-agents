# Deforming a twelve-sided pyramid base

The initial twelve lateral planes are labels 3, 4, 5, 6, 7, 8, 9, 10, 11, 14, 15 and 19 of the [centrally symmetric twenty-side witness](../frustum-twenty/README.md). The search varies the base polygon, recomputes its area centroid and allows shear. One hundred SLSQP runs chose local blocker inequalities, followed by 260 runs with acyclic blocker assignments. These finite numerical searches produced no thirteen-face witness. The smallest remaining stability margin was about 1.9 × 10⁻¹¹ in the stored scaling.

Run `python -IBS replay.py` to evaluate the two saved decimal configurations with rational arithmetic. Each has three strictly stable facets. The optional search programs require NumPy and SciPy and write their current best result locally.
