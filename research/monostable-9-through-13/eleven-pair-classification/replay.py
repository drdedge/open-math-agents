"""Verify all surviving eleven-label trees for each two-source relaxation separately."""
from collections import Counter
from contextlib import redirect_stdout
from functools import cache
import gzip
import io
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SOURCE = ROOT / 'eleven-source-witnesses'
sys.path[:0] = [str(HERE), str(SOURCE)]
from arc_formula import construct, check
from full_sources import check as full_sources
from twoarc import det, pts, verify as root_arc
from verify_cap import forms, pairs, definite, replay as replay_dual

@cache
def size(t):
    return 1 + sum(map(size, t))

@cache
def forest(total, least):
    if total == 0:
        return [()]
    return [(head, *tail) for k in range(least, total + 1)
            for head in forest(k - 1, 1) for tail in forest(total - k, k)
            if not tail or size(tail[0]) != k or head <= tail[0]]

def parents(t):
    result = []
    def visit(node, index):
        for child in node:
            result.append(index)
            visit(child, len(result))
    visit(t, 0)
    return result

def orbit(t, marked, i=0):
    return (i == marked, tuple(sorted(orbit(t, marked, j)
            for j, parent in enumerate(t, 1) if parent == i)))

def check_arc(tree, source, data):
    spec = data['spec']
    root_arc(tree, spec)
    v = pts(tree, spec)
    vertices = []
    for triple in data['triples']:
        assert len(triple) == len(set(triple)) == 3
        assert all(type(k) is int and 0 <= k < 11 and k != source for k in triple)
        a,b,c = (v[k] for k in triple)
        vertices.append(tuple((10*a[j] + 10*b[j] + 7*c[j])/27 for j in (0,1)))
    a,b,c = vertices
    def sub(x,y):
        return tuple(s-t for s,t in zip(x,y))
    ac,bc = sub(a,c),sub(b,c)
    q = tuple(-x/3 for x in v[source])
    qc = sub(q,c)
    d = det(ac,bc)
    assert d
    alpha,beta = det(qc,bc)/d,det(ac,qc)/d
    assert min(alpha,beta,1-alpha-beta) >= 0
    assert all(alpha*a[j]+beta*b[j]+(1-alpha-beta)*c[j]==q[j] for j in (0,1))

@cache
def coefficients(tree):
    return [[(i,w*(1+(a!=b))) for i,(w,(a,b)) in enumerate(zip(row,pairs)) if w]
            for row in forms(tree,-1)]

def check_blocks(tree, source, z):
    X = z['X']
    assert z['labels'] == [0,source] and len(z['weights']) == 2
    index = {pair:i for i,pair in enumerate(pairs)}
    def col(a,b):
        return index[min(a,b),max(a,b)]
    def positive(m):
        assert len(m)==len(pairs) and all(type(x) is int for x in m)
        assert definite(m)
        assert all(sum(w*m[i] for i,w in sparse)>=0 for sparse in coefficients(tuple(tree)))
    positive(X)
    for h,weights in zip(z['labels'],z['weights']):
        targets = [k for k in range(11) if k!=h]
        assert len(weights)==len(targets) and list(map(sum,zip(*weights)))==X
        assert all(X[col(a,h)] + 3*sum(w[col(a,k)] for w,k in zip(weights,targets))==0
                   for a in range(11))
        for w in weights:
            positive(w)
            positive([10*x-27*y for x,y in zip(X,w)])

def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    trees = list(map(parents,forest(10,1)))
    assert len(trees)==len(set(map(tuple,trees)))==1842
    targets = json.loads((SOURCE/'targets.json').read_text())
    assert len(targets)==581 and all(trees[int(k)]==t for k,t in targets.items())
    exclusions = {1:set(),2:set()}
    for p in sorted((ROOT/'eleven-centroid').glob('cert-*.json.gz')):
        z=json.loads(gzip.decompress(p.read_bytes()))
        k=p.name.split('-')[1]
        assert z['parents']==targets[k]
        if len(z['labels'])>2:
            continue
        with redirect_stdout(io.StringIO()):
            replay_dual(p)
        exclusions[len(z['labels'])].add(k)
    assert len(exclusions[1])==136 and len(exclusions[2])==149
    assert exclusions[1].isdisjoint(exclusions[2])
    common=set(map(str,full_sources()))
    archived=json.loads(gzip.decompress((HERE/'witnesses.json.gz').read_bytes()))
    assert len(common)==104 and len(archived)==192 and not common.intersection(archived)
    assert common|set(archived)==set(targets)-exclusions[1]-exclusions[2]
    tally=Counter()
    for k, records in archived.items():
        t=targets[k]
        covered=set()
        for label,record in records.items():
            h=int(label)
            assert 1<=h<11 and orbit(t,h) not in covered
            kind=record[0]
            if kind=='formula':
                check(t,[0,h],construct(t,[0,h]),forms,pairs)
            elif kind=='arc':
                check_arc(t,h,record[1])
            else:
                assert kind=='block'
                check_blocks(t,h,record[1])
            covered.add(orbit(t,h))
            tally[kind]+=1
        assert covered=={orbit(t,h) for h in range(1,11)}
    for t in targets.values():
        # Gram e_0 e_0^T serves every pair of nonroot source labels.
        assert all(row[0]>=0 for row in forms(t,-1))
    print('Canonical trees 1842, geometric targets 581, root-source exclusions 136, additional pair exclusions 149.')
    print('Survivors 296. Common all-source examples 104. Separate pair witnesses 192.')
    print('Checked marked-source orbit witnesses:', dict(sorted(tally.items())))
    print('All root-free pairs admit the single nonzero root-vector construction.')

if __name__=='__main__':
    main()
