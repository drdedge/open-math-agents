"""Replay planar rational witnesses for feasibility of the Gram relaxation."""
import gzip
import json
from pathlib import Path
from verify import canonical_shape, shapes

def cross(o,a,b):return (a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0])
def hull(points):
    ordered=sorted(set(map(tuple,points)))
    def chain(seq):
        stack=[]
        for v in seq:
            while len(stack)>1 and cross(stack[-2],stack[-1],v)<=0:stack.pop()
            stack.append(v)
        return stack
    return chain(ordered)[:-1]+chain(ordered[::-1])[:-1]
def verify(row):
    p=row['parents'];A=row['points']
    assert len(p)==8 and all(type(v)is int and 0<=v<i for i,v in enumerate(p,1))
    assert len(A)==9 and all(len(v)==2 and all(type(q)is int for q in v) for v in A)
    H=hull(A);assert len(H)>=3
    for u,v in zip(H,H[1:]+H[:1]):
        for a in A:
            assert cross([3*c for c in u],[3*c for c in v],[-c for c in a])>0
    def dot(i,j):return sum(x*y for x,y in zip(A[i],A[j]))
    d=[0]
    for parent in p:d.append(d[parent]+1)
    for i,parent in enumerate(p,1):
        assert dot(i,parent)>dot(i,i)
        for k,v in enumerate(d):
            if v<d[i]-1:assert dot(i,i)>dot(i,k)
            if v==d[i]-1 and k!=parent:assert dot(i,parent)>dot(i,k)
    return canonical_shape(p)
if __name__=='__main__':
    here=Path(__file__).parent
    data=json.loads((here/'witnesses.json').read_text())
    covered={canonical_shape(r['parents'])for r in json.loads(gzip.decompress((here/'nine.json.gz').read_bytes()))}
    realized={verify(r)for r in data}
    assert len(realized)==len(data) and not (realized&covered)
    print(len(realized),'strict planar Gram witnesses;',len(shapes(9)-realized-covered),'Gram cases unclassified')
