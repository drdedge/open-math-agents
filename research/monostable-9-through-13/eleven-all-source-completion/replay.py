"""Verify integer witnesses for the ordinary eleven-source Gram relaxation."""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/'eleven-source-witnesses'), str(ROOT/'eleven-face')]
import verify_cap as gram
from verify import trees

TARGETS = {1602,1641,1661,1663,1696,1697,1745,1761,
           1765,1767,1783,1793,1804,1806,1816,1820}


def parents(tree):
    result = []
    def visit(node, index):
        for child in node:
            result.append(index)
            visit(child,len(result))
    visit(tree,0)
    return result


def check(path, tree):
    p, X, sources = json.loads(gzip.decompress(path.read_bytes()))
    assert p == parents(tree)
    fs = [[c*(1+(a!=b)) for c,(a,b) in zip(f, gram.pairs)]
          for f in gram.forms(p,-1)]
    def cone(B):
        assert len(B)==gram.D and all(type(x) is int for x in B)
        assert gram.definite(B)
        assert all(sum(u*x for u,x in zip(f,B)) >= 0 for f in fs)
    cone(X)
    assert len(sources)==gram.N
    for h, blocks in enumerate(sources):
        others = [k for k in range(gram.N) if k!=h]
        assert len(blocks)==len(others)
        assert list(map(sum,zip(*blocks)))==X
        for i in range(gram.N):
            assert X[gram.col(i,h)] + 3*sum(B[gram.col(i,k)] for B,k in zip(blocks,others)) == 0
        for B in blocks:
            cone(B)
            cone([10*x-27*y for x,y in zip(X,B)])


def verify_all():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    forest = trees(11)
    assert len(forest)==1842 and gram.N==11
    verified = set()
    for proof in sorted((HERE/'primals').glob('*.json.gz')):
        k = int(proof.name.split('.')[0])
        assert proof.name==f'{k}.json.gz' and 0<=k<len(forest) and k not in verified
        check(proof,forest[k])
        verified.add(k)
    assert verified == TARGETS
    print('All eleven sources verified on',len(verified),'canonical trees:',sorted(verified))
    return verified


if __name__ == '__main__':
    verify_all()
