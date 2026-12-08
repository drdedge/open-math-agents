"""Verify joint row feasibility or robust common-mass exclusions at fixed normals."""
import json
import lzma
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path

HERE = Path(__file__).resolve().parent


def reject(A,cert):
    sources = cert['sources']
    k = len(sources)
    assert k in (2,3) and len(set(sources)) == k
    free = [j for j in range(len(A)) if j not in sources]
    den = cert['den']
    y = [[F(v,den) for v in row] for row in cert['y']]
    al = [[F(v,den) for v in row] for row in cert['alpha']]
    assert len(y)==len(al)==k and all(len(v)==len(free) for v in al)
    assert all(m>=0 for row in al for m in row)
    assert all(sum(column)>=1 for column in zip(*al))
    U = F(0)
    for h,i in enumerate(sources):
        beta,direction = y[h][0],y[h][1:]
        assert len(direction)==len(A[0])
        proj = [sum(t*q for t,q in zip(direction,a)) for a in A]
        U += beta-proj[i]/3
        for j,p in enumerate(proj):
            if j==i:
                continue
            budget = al[h][free.index(j)] if j in free else 0
            U += F(10,27)*max(0,budget-beta-p)
    limit = {2:F(1,3),3:F(1,9)}[k]
    lipschitz = F(4,3)*sum(abs(x) for row in y for x in row[1:])
    assert U < limit and lipschitz>0
    radius = (limit-U)/(2*lipschitz)
    assert U+radius*lipschitz<limit
    return radius


def accept(A,W):
    rows = [[F(m) for m in row] for row in W]
    n = len(A)
    assert len(rows)==n and all(len(row)==n for row in rows)
    for i,row in enumerate(rows):
        assert sum(row)==1 and row[i]==0
        assert all(0<m<F(10,27) for j,m in enumerate(row) if j!=i)
        assert all(sum(m*a[d] for a,m in zip(A,row))==-A[i][d]/3 for d in range(len(A[0])))
    for k,lim in [(2,F(1,3)),(3,F(1,9))]:
        assert all(sum(min(column) for column in zip(*choice))>lim
                   for choice in combinations(rows,k))


def main():
    manifests={'planar-data':HERE.parent/'ten-all-source/planar-data',
               'space-data':HERE.parent/'ten-gram-supports/space-data'}
    remaining=json.loads((HERE.parent/'remaining-ten.json').read_text())
    expected={(kind,int(path.stem)) for kind,folder in manifests.items()
              for path in folder.glob('*.json') if json.loads(path.read_text())[0] in remaining}
    records=json.loads(lzma.decompress((HERE/'certificates.json.xz').read_bytes()))
    assert len(expected)==len(records)==50 and {(k,i) for k,i,_ in records}==expected
    passed=0; radii=[]
    for kind,index,proof in records:
        _,points=json.loads((manifests[kind]/f'{index}.json').read_text())
        scale=max(abs(v) for a in points for v in a)
        A=[[F(v,scale) for v in p] for p in points]
        if 'weights' in proof:
            accept(A,proof['weights']); passed+=1
        else:
            checks=proof['duals']
            assert [len(x['sources']) for x in checks]==[2,3]
            radii.append((kind,index,*[reject(A,c) for c in checks]))
    assert passed==35 and len(radii)==15
    for col in (2,3):
        lo=min(row[col] for row in radii)
        assert lo > F(1,320000)
        print(f'Minimum certified {col}-source coordinate radius = {lo}')
    print('Simultaneous exact row witnesses on 35 controls; both tests exclude neighborhoods of 15 controls.')


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
