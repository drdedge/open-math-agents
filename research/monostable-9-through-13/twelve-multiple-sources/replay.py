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


def check_prefix(shapes, result):
    supplement = HERE / 'prefix'
    examined = {i for i,t in enumerate(shapes) if parents(t)[:8] == [0,1,1,1,1,5,6,7]}
    closed = {3018, *range(3028,3036)}
    feasible = {3036,3037,3038}
    assert examined == closed | feasible
    for i in sorted(closed):
        directory = HERE if i in result else supplement
        path = directory / f'cert-{i}--1-0_1_5.json.gz'
        data = record(path)
        assert data['parents'] == parents(shapes[i]) and data['labels'] == [0,1,5]
        if i not in result:
            check_dual(path)
    def primal(i, labels):
        code = '_'.join(map(str, labels))
        path = supplement / f'primal-{i}-{code}.gz'
        check_primal(parents(shapes[i]), labels, record(path))
        print('exact feasible sources', i, labels)

    for i in sorted(feasible):
        primal(i, [0,1,5])
    print('canonical prefix family', sorted(examined), 'excluded', sorted(closed), 'feasible', sorted(feasible))
    for i in (3033,3035):
        for labels in combinations((0,1,5), 2):
            primal(i, list(labels))
        print('inclusion-minimal infeasible triple', i, [0,1,5])
    for i, labels in [(3026,[0,1]),(3026,[0,5]),(3032,[0,1]),(3032,[0,5]),(3034,[0,1]),(3034,[0,5]),(3457,[0,3])]:
        code = '_'.join(map(str, labels))
        path = supplement / f'cert-{i}--1-{code}.json.gz'
        assert record(path)['parents'] == parents(shapes[i])
        check_dual(path)
    for i in (3026,3032,3034):
        primal(i, [1,5])
    primal(3458, [0,3])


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
    assert set(result) == {213, 252, 3026, 3027, 3032, 3033, 3034, 3035, 3139, 3195, 3440, 3457}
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
    check_prefix(shapes, result)
    return result


if __name__ == '__main__':
    main()
