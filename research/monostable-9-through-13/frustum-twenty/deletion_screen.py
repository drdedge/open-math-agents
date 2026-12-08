"""Floating-point sweep of fixed lateral-plane deletions. Requires NumPy."""
from contextlib import redirect_stdout
from io import StringIO
from itertools import combinations, islice

import numpy as np

with redirect_stdout(StringIO()):
    import verify

vertices = np.array(verify.vertices, dtype=float)
center = np.array(verify.s, dtype=float)
relative = vertices-center
h = float(verify.h)


def screen(sides, ratio, bistable=None):
    b = 3*(1+ratio+ratio**2+ratio**3)/(1+ratio+ratio**2-3*ratio**3)
    t = 3*(1+ratio+ratio**2+ratio**3)/((1-ratio)*(3+2*ratio+ratio**2))
    normals = list(np.column_stack((vertices, np.full(20, h))))
    normals.append(-b*np.r_[center, h])
    if ratio:
        normals.append(t*np.r_[center, h])
    gram = np.inner(normals, normals)
    subsets = combinations(range(20), sides)
    count = 0
    histogram = np.zeros(sides+3, dtype=int)
    gap = np.inf
    while batch := list(islice(subsets, 1500)):
        ids = np.array(batch)
        a = relative[ids]
        b_next = np.roll(a, -1, axis=1)
        det = a[:, :, 0]*b_next[:, :, 1]-a[:, :, 1]*b_next[:, :, 0]
        # The 20 centrally symmetric directions have antipodes 10 steps apart.
        # Exactly the gaps of at least 10 steps give unbounded sections.
        gaps = (np.roll(ids, -1, axis=1)-ids) % 20
        valid = np.all(gaps < 10, axis=1)
        ids, a, b_next, det = ids[valid], a[valid], b_next[valid], det[valid]
        if not len(ids):
            continue
        assert np.all(det < 0)
        corners = np.stack((b_next[:, :, 1]-a[:, :, 1],
                            a[:, :, 0]-b_next[:, :, 0]), axis=2)/det[:, :, None]
        after = np.roll(corners, -1, axis=1)
        cross = corners[:, :, 0]*after[:, :, 1]-corners[:, :, 1]*after[:, :, 0]
        # The mean of (1-lambda) is 1, so this lambda=0 polygon centroid
        # equals the X-coordinate of the volume centroid.
        centroid = ((corners+after)*cross[:, :, None]).sum(axis=1)/(3*cross.sum(axis=1)[:, None])
        ids = np.c_[ids, np.tile(np.arange(20, len(normals)), (len(ids), 1))]
        den = np.ones(ids.shape)
        den[:, :sides] -= np.einsum('ijk,ik->ij', a, centroid)
        assert np.all(den > 0)
        # Translated polar normals are normals[i]/den[i].  Clear positive
        # denominators before evaluating pairwise blocking inequalities.
        stress = (gram[ids[:, :, None], ids[:, None, :]]*den[:, :, None]
                  - gram.diagonal()[ids][:, :, None]*den[:, None, :])
        diag = np.arange(ids.shape[1])
        stress[:, diag, diag] = -np.inf
        scores = stress.max(axis=2)
        stable = (scores < 0).sum(axis=1)
        histogram += np.bincount(stable, minlength=len(histogram))
        gap = min(gap, -np.partition(scores, 1, axis=1)[:, 1].max())
        if bistable is not None:
            bistable.extend(ids[stable == 2, :sides].tolist())
        count += len(ids)
    minimum = np.flatnonzero(histogram)[0]
    print(f'{sides:2} {ratio:5.2f} {count:7} {minimum:2} {histogram[minimum]:6} {gap:.8g}')


if __name__ == '__main__':
    print(' n ratio bounded min  count second-stability-margin')
    for n, ratio in [(12, 0), (11, .01)] + [(n, 0) for n in range(13, 20)]:
        screen(n, ratio)
