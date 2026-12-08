"""Exact bound on an inserted normal's opposite-source coefficient."""
import gzip
import json
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(ROOT/'eleven-source-witnesses'),str(ROOT/'eleven-face')]
from verify_cap import forms as seed_forms
from verify import trees

PARENTS=[0,1,1,1,4,5,6,6,8,9]
SOURCES=[0,1,4]
N=12
PAIRS=[(i,j) for j in range(N) for i in range(j+1)]
D=len(PAIRS)
def col(i,j):
    return PAIRS.index((min(i,j),max(i,j)))

def equalities():
    eq=[]
    off=1
    for h in SOURCES:
        targets=[k for k in range(N) if h!=k]
        w={k:off+j for j,k in enumerate(targets)}
        off+=len(targets)
        for k in targets:
            a,b=(1,500) if k==11 else (10,27)
            for t in range(D):
                eq.append({t:-a,D*w[k]+t:b,D*off+t:1})
            off+=1
        for t in range(D):
            eq.append({t:-1}|{D*w[k]+t:1 for k in targets})
        for i in range(N):
            eq.append({col(i,h):1}|{D*w[k]+col(i,k):3 for k in targets})
    return off,eq

def positive_definite(packed):
    m=[[packed[col(i,j)] for j in range(N)] for i in range(N)]
    previous=1
    for k in range(N):
        pivot=m[k][k]
        if pivot<=0:
            return False
        for i in range(k+1,N):
            for j in range(i,N):
                value,remainder=divmod(pivot*m[i][j]-m[k][i]*m[k][j],previous)
                assert remainder==0
                m[i][j]=m[j][i]=value
        previous=pivot
    return True

def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    canonical=[]
    def visit(t,i):
        for child in t:
            canonical.append(i)
            visit(child,len(canonical))
    forest=trees(11)
    assert len(forest)==len(set(forest))==1842
    visit(forest[1232],0)
    assert canonical==PARENTS
    z=json.loads(gzip.decompress((HERE/'cap-1-500.gz').read_bytes()))
    assert z['labels']==SOURCES and z['parents']==PARENTS and z['omit'] is True and z['cap']=='1/500'
    rows=[row+[0]*N for row in seed_forms(PARENTS,-1)]
    bound=[0]*D
    bound[0]=2
    bound[-1]=-2
    rows.append(bound)
    assert all(len(row)==D for row in rows)
    n,eq=equalities()
    assert len(z['weights'])==n==67 and len(z['equal'])==len(eq)
    blocks=[]
    for w in z['weights']:
        assert len(w)==len(rows) and all(type(x)is int and x>=0 for x in w)
        blocks.append([-2*sum(c*r[t] for c,r in zip(w,rows)) for t in range(D)])
    for w,r in zip(z['equal'],eq):
        assert type(w)is int
        for idx,value in r.items():
            b,t=divmod(idx,D)
            blocks[b][t]-=w*value*(1+(PAIRS[t][0]==PAIRS[t][1]))
    assert all(positive_definite(block) for block in blocks)
    print('Certified 67 positive-definite integer blocks for seed 1232 and one added normal.')
    print('Some retained source among 0, 1, 4 assigns the extra normal weight > 1/500.')
    print('The extra facet has cone-volume fraction > 1/2000.')

if __name__=='__main__':
    main()
