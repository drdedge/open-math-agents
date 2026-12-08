import json
from pathlib import Path
from itertools import combinations
def check(p,A):
    assert len(p)==9 and len(A)==10 and all(len(x)==2 and all(type(v)is int for v in x)for x in A)
    assert all(type(parent)is int and 0<=parent<i for i,parent in enumerate(p,1))
    d=[0]
    for parent in p:d.append(d[parent]+1)
    def dot(i,j):return sum(x*y for x,y in zip(A[i],A[j]))
    def area(a,b,c):return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])
    assert any(area(*V)!=0 for V in combinations(A,3))
    assert len(set(map(tuple,A)))==10
    for i,par in enumerate(p,1):
        assert dot(i,par)>dot(i,i)
        for k,dep in enumerate(d):
            if dep<d[i]-1:assert dot(i,k)<dot(i,i)
            if dep==d[i]-1 and k!=par:assert dot(i,k)<dot(i,par)
    for a,b in combinations(A,2):
        for sg in(-1,1):
            u=[sg*(a[1]-b[1]),sg*(b[0]-a[0])]
            f=[sum(x*y for x,y in zip(u,v))for v in A]
            for h in range(10):
                z=sorted(f[:h]+f[h+1:]);assert 10*z[0]+10*z[1]+7*z[2]<-9*f[h]
if __name__=='__main__':
    root=Path(__file__).parent;db=json.loads((root/'targets.json').read_bytes())
    for f in sorted((root/'planar-data').glob('*.json')):
        p,A=json.loads(f.read_bytes());assert p==db[f.stem];check(p,A);print(f.stem,'verified')
