"""Verify the 112-block angular primal for the root-leaf extension of tree 1232."""
import gzip
import json
import sys
from fractions import Fraction
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE.parent / 'twelve-two-centroid'), str(HERE.parent / 'eleven-angular-sources')]
from classify_full import forest, parents
from verify_cap import N, pairs, col, forms, definite
from geometry import geometry
from mass_bounds import intervals


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate replay.')
    base = parents(forest(10, 1)[1232])
    tree = parents(forest(11, 1)[1232])
    mapping = [0, *range(2, 12)]
    assert base == [0, 1, 1, 1, 4, 5, 6, 6, 8, 9]
    assert tree == [0, *[mapping[p] for p in base]]
    labels = [mapping[h] for h in (0, 1, 2, 4, 5)]
    assert N == 12 and labels == [0, 2, 3, 5, 6]

    X, weights = json.loads(gzip.decompress((HERE / 'primal-1232.gz').read_bytes()))
    def packed(row):
        return len(row) == len(pairs) and all(type(a) is int for a in row)
    assert packed(X) and len(weights) == len(labels)
    assert all(len(ws) == N-1 and all(packed(w) for w in ws) for ws in weights)
    depth_bounds, limits = intervals(tuple(tree))
    constraints = forms(tree, -1) + geometry(tree)
    def check_block(entries):
        denominator = lcm(*(Fraction(a).denominator for a in entries))
        row = [int(a * denominator) for a in entries]
        assert definite(row)
        gram = [w * (1 + (a != b)) for w, (a, b) in zip(row, pairs)]
        assert all(sum(v * c for v, c in zip(gram, form)) >= 0 for form in constraints)

    check_block(X)
    count = 1
    for h, rows in zip(labels, weights):
        ks = [k for k in range(N) if k != h]
        assert all(sum(values) == x for values, x in zip(zip(*rows), X))
        for a in range(N):
            assert X[col(h, a)] + 3 * sum(w[col(a, k)] for w, k in zip(rows, ks)) == 0
        for k, w in zip(ks, rows):
            lo, hi = limits[k-1] if h == 0 else (0, Fraction(10, 27))
            check_block([y - lo*x for y, x in zip(w, X)])
            check_block([hi*x - y for y, x in zip(w, X)])
            count += 2
        if h == 0:
            check_block([sum(depth_bounds[k] * w[i] for k, w in zip(ks, rows)) - Fraction(x, 3)
                         for i, x in enumerate(X)])
            count += 1
    assert count == 112
    print('Twelve-face tree 1232, sources', labels, 'verified positive-definite blocks', count)


if __name__ == '__main__':
    main()
