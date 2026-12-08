"""Independently replay the twelve-label weak capped duals and their companion primals."""
import gzip
import json
import sys
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'twelve-two-centroid'))
from classify_full import forest, parents
from verify_cap import D, N, col, definite, forms, pairs, replay as check_dual


def record(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def check_primal(tree, labels, data):
    X, weights = data['X'], data['weights']
    assert data['labels'] == labels and len(weights) == len(labels)
    constraints = forms(tree, -1)
    def block(matrix):
        assert len(matrix) == D and all(type(x) is int for x in matrix)
        assert definite(matrix)
        values = [x * (1 + (a != b)) for x, (a,b) in zip(matrix, pairs)]
        assert all(sum(x*y for x,y in zip(values,row)) >= 0 for row in constraints)
    block(X)
    for h, ws in zip(labels, weights):
        ks = [k for k in range(N) if k != h]
        assert len(ws) == len(ks) and list(map(sum, zip(*ws))) == X
        for a in range(N):
            assert X[col(a,h)] + 3 * sum(w[col(a,k)] for w,k in zip(ws,ks)) == 0
        for w in ws:
            block(w)
            block([10*x - 27*y for x,y in zip(X,w)])


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate replay.')
    shapes = forest(11,1)
    assert len(shapes) == 4766
    result = {}
    for path in sorted(HERE.glob('cert-*.json.gz')):
        k = int(path.name.split('-')[1])
        tree = parents(shapes[k])
        data = record(path)
        assert data['parents'] == tree and k not in result
        check_dual(path)
        result[k] = tree
        print('whole-tree exclusion', k, tree)
    assert set(result) == {213, 252, 3035, 3139, 3195, 3440, 3457}
    observed = {}
    for path in sorted(HERE.glob('primal-*.gz')):
        _, index, code = path.stem.split('-')
        labels = list(map(int,code.split('_')))
        assert len(labels) == 2
        observed.setdefault(int(index),set()).add(tuple(labels))
        check_primal(result[int(index)],labels,record(path))
        print('exact feasible pair',index,labels)
    for k in (3139,3195):
        assert observed[k] == set(combinations((0,1,4),2))
    return result


if __name__ == '__main__':
    main()
