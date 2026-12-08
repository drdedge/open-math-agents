"""Finite one-blocker-switch affine-metric search. Requires NumPy and SciPy."""
import numpy as np
from scipy.optimize import linprog

from deletion_screen import center, relative, screen, vertices


def metric_coefficients(x, y):
    return np.stack([x[..., 0]*y[..., 0], x[..., 1]*y[..., 1], x[..., 2]*y[..., 2],
                     x[..., 0]*y[..., 1]+x[..., 1]*y[..., 0],
                     x[..., 0]*y[..., 2]+x[..., 2]*y[..., 0],
                     x[..., 1]*y[..., 2]+x[..., 2]*y[..., 1]], axis=-1)


def find_metric(rows):
    # Each row must evaluate positively on one common symmetric positive
    # definite metric. Its trace can be fixed at one by homogeneity.
    cons = np.c_[-rows, np.ones(len(rows))]
    rhs = np.zeros(len(rows))
    for _ in range(20):
        result = linprog([0]*6+[-1], A_ub=cons, b_ub=rhs,
                         A_eq=[[1, 1, 1, 0, 0, 0, 0]], b_eq=[1],
                         bounds=[(0, 1)]*3+[(-.5, .5)]*3+[(-1, 1)])
        if not result.success or result.x[-1] < 1e-9:
            return None
        xx, yy, zz, xy, xz, yz, _ = result.x
        matrix = np.array([[xx, xy, xz], [xy, yy, yz], [xz, yz, zz]])
        values, vectors = np.linalg.eigh(matrix)
        if values[0] > 1e-9:
            return matrix
        cuts = np.array([metric_coefficients(v, v) for v in vectors.T[values < 1e-9]])
        cons = np.r_[cons, np.c_[-cuts, np.zeros(len(cuts))]]
        rhs = np.r_[rhs, np.full(len(cuts), -1e-7)]
    return None


def test(ids, ratio):
    a = relative[ids]
    b = np.roll(a, -1, axis=0)
    det = a[:, 0]*b[:, 1]-a[:, 1]*b[:, 0]
    x = np.stack([b[:, 1]-a[:, 1], a[:, 0]-b[:, 0]], axis=1)/det[:, None]
    y = np.roll(x, -1, axis=0)
    area = x[:, 0]*y[:, 1]-x[:, 1]*y[:, 0]
    centroid = ((x+y)*area[:, None]).sum(axis=0)/(3*area.sum())
    normals = np.c_[vertices[ids], np.ones(len(ids))]/(1-a@centroid)[:, None]
    large = 3*(1+ratio+ratio**2+ratio**3)/(1+ratio+ratio**2-3*ratio**3)
    small = 3*(1+ratio+ratio**2+ratio**3)/((1-ratio)*(3+2*ratio+ratio**2))
    normals = np.r_[normals, [-large*np.r_[center, 1]]]
    if ratio:
        normals = np.r_[normals, [small*np.r_[center, 1]]]
    stress = metric_coefficients(normals[:, None, :], normals[None, :, :]-normals[:, None, :])
    indices = np.arange(len(normals))
    original = stress@np.array([1, 1, 1e-6, 0, 0, 0])
    original[indices, indices] = -np.inf
    primary = original.argmax(axis=1)
    stable = np.flatnonzero(original.max(axis=1) < 0)
    assert len(stable) == 2
    for root in stable:
        alternate = next(i for i in stable if i != root)
        for blocker in np.argsort(-original[alternate]):
            if blocker == alternate:
                continue
            parents = primary.copy()
            parents[alternate] = blocker
            matrix = find_metric(np.delete(stress[indices, parents], root, axis=0))
            if matrix is not None:
                return matrix
    return None


if __name__ == '__main__':
    for sides, ratio in [(12, 0), (11, .01)]:
        controls = []
        screen(sides, ratio, controls)
        successes = 0
        for subset in controls:
            metric = test(subset, ratio)
            if metric is not None:
                print(subset, metric)
                successes += 1
        print(f'{sides} sides, {len(controls)} controls, {successes} successes')
