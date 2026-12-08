import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from ball import F,geometry,check,rows,dot

def controls():
    for sy in (True,False):
        for vanished in range(3):
            n=13-(4 if sy else 3)+vanished
            for pick in (0,1):
                mask=((1<<n)-1)<<(2*pick)
                i,j=(2,7) if pick else (0,n-1)
                yield sy,mask,i,j,(F(3,2) if pick else F(1,3)),[(9,7),(0,7),(0,0)][vanished]
        n=11 if sy else 12
        for i,j,k in [(0,n-1,F(1,4)),(3,n-1,F(1,4)),(1,7,F(8)),(4,9,F(1))]:
            yield sy,(1<<n)-1,i,j,k,(0,0)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    cases=list(controls());assert len(set(cases))==20
    for sy,mask,i,j,k,off in cases:
        G=geometry(mask,i,j,k,sy,off);assert len(G[0])==13
        value,(p,d),N,C=check(G);rr=rows(G)
        assert d*d>dot(p,p) and sum(all(dot(a,p)+d*a[3]<0 for a in row) for row in rr)==value==2
        print('symmetric' if sy else 'single floor',mask,i,j,k,off,'minimum',value,'projections inside ball',C,flush=True)
