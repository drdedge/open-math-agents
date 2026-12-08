"""A strict capped-planar-source separation from the global moment flow."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import runpy
import gzip
import json

edge = runpy.run_path(str(Path(__file__).resolve().parents[1]/'ten-edge-covariance/replay.py'))
geometry, dot = edge['geometry'], edge['dot']


def check_prism(cut):
    d = 1/cut
    raw = [(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),
           (d,d,0),(-d,d,0),(-d,-d,0),(d,-d,0),(0,0,1),(0,0,-1)]
    A,H,centers,_ = geometry(raw,condition=False)
    offsets = [F(1,20),F(1,20),-F(1,20),-F(1,20),0,0,0,0,0,0]
    altered = [(x,y,z+t) for (x,y,z),t in zip(centers,offsets)]
    edge['check_flow'](A,H,altered)
    h = [x/3 for x in H]
    near = [(sx*x,sy*y,z) for sx,sy,z in product((-1,1),repeat=3)
            for x,y in ((1,cut-1),(cut-1,1))]
    sources=[]
    for k,a in enumerate(A):
        M = [mass*(1-dot(a,y)) for mass,y in zip(h,altered)]
        sources.append(M)
        for j,y in enumerate(altered):
            mean = 1-dot(a,y)
            for v in near:
                if dot(A[j],v)==1:
                    slack = 1-dot(a,v)
                    assert 0<=slack<=3*mean and 0<=4-slack<=3*(4-mean)
        cov = [[sum((3*m-w)*v[s]*v[t] for m,w,v in zip(M,h,A))
                for t in range(3)] for s in range(3)]
        assert cov[0][0]>0 and cov[0][0]*cov[1][1]>cov[0][1]**2 and edge['det'](*cov)>0
        for m in range(11):
            for subset in combinations(range(10),m):
                T = sum((h[i] for i in subset),F(0))
                S = sum((M[i] for i in subset),F(0))
                assert 5*T>=S and (5*T-S)**3 >= 64*T**4
    shared_two=min(sum(min(x,y) for x,y in zip(a,b)) for a,b in combinations(sources,2))
    shared_three=min(sum(min(x,y,z) for x,y,z in zip(a,b,c)) for a,b,c in combinations(sources,3))
    assert shared_two>=F(1,3) and shared_three>=F(1,9)
    print('Minimum pair and triple overlaps in the altered flow:',shared_two,shared_three)
    direction=(1,0,1)
    assert dot(A[0],direction)==dot(A[8],direction)==1
    upper=sum(min(x,y)*max(0,-dot(a,direction)) for x,y,a in zip(sources[0],sources[8],A))
    if cut==F(19,10):
        assert upper==F(65,199)<F(1,3)
        print('Pair (0,8): maximum negative projection of a dominated common row is 65/199 < 1/3.')
    else:
        records=json.loads(gzip.decompress(Path(__file__).with_name('common-witnesses.gz').read_bytes()))
        assert len(records)==165
        for count in (2,3):
            for ids in combinations(range(10),count):
                v=list(map(F,records[''.join(map(str,ids))]))
                common,p=v[:10],v[10:]
                assert len(p)==count and sum(p)==1 and min(p)>=0
                if count==2:
                    assert min(p)>=F(27,64) and max(p)<=F(37,64)
                assert sum(common)>=F(1,3 if count==2 else 9)
                for j,w in enumerate(common):
                    assert 0<=w<=min(sources[i][j] for i in ids)
                for axis in range(3):
                    assert 3*sum(w*a[axis] for w,a in zip(common,A))==-sum(w*A[i][axis] for w,i in zip(p,ids))
        print('Verified 45 pair and 120 triple dominated barycentric rows for the second prism.')
    # On F0 only bottom facet 9 has negative vertical normal. Its atom for
    # top source 8 is forced by the vertical component of the planar identity.
    dz = altered[0][2]
    gamma = (1+dz)/(2*(1-dz))
    assert gamma==F(21,38) and (4-gamma)**2<12
    # The remaining weight can be split between the two horizontal conormals
    # with opposite y components, proving uncapped feasibility for this row.
    def tangential(j):
        slack=1-dot(A[j],altered[0])
        return tuple(F(A[j][i])/slack for i in (1,2))
    for t in range(2):
        assert gamma*tangential(9)[t] + (1-gamma)*(tangential(4)[t]+tangential(7)[t])/2 == -tangential(8)[t]/2
    print('Ten-face prism: all global subset-mass, row-covariance and facet vertex bounds pass; planar source 8 on facet 0 forces atom 21/38.')


def main():
    for cut in (F(19,10),F(3,2)):
        check_prism(cut)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
