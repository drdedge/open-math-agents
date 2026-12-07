"""Certify attained values of linear functions on facets by rational Gram bounds."""
from fractions import Fraction as F
import json,gzip
from pathlib import Path
from collections import defaultdict
import moment_base as mb

def sides(tree,j,ray,facet,coeff):
    normal=mb.dot(ray,mb.vector(facet))
    offset=sum(coeff)
    direction=mb.dot(ray,{i:c for i,c in enumerate(coeff) if c})
    value=mb.sum_forms((offset,normal),(-1,direction))
    return normal,value

def forms(tree,j):
    assert tree in (254,278) and j in range(9)
    mb.TREE=tree
    return mb.rows(mb.TREES[tree],[[0,j]],ordered=True,minimize=True)+mb.ancestor_forms(mb.TREES[tree])

def matrix(row):
    return [[(2 if i==j else 1)*row.get(mb.ix(i,j),0) for j in range(9)] for i in range(9)]

def form_for(D,value,lower,num,den):
    # Assumption that the claimed bound fails, weakened to allow equality.
    sign=1 if lower else -1
    return mb.sum_forms((sign*num,D),(-sign*den,value))

def check(tree,j,records):
    from check import definite
    allowed=mb.probes(j);base=forms(tree,j);mats=[matrix(r) for r in base]
    for ir,cs,lower,num,den,w in records:
        assert type(ir) is int and 0<=ir<len(allowed)
        assert type(lower) is bool and len(cs)==9 and all(type(x)is int for x in cs)
        assert type(num)is int and type(den)is int and den>0
        ray,p=allowed[ir];D,v=sides(tree,j,ray,p,cs)
        M=[*mats,matrix(form_for(D,v,lower,num,den))]
        assert len(w)==len(M) and all(type(x)is int and x>=0 for x in w)
        tot=[[ -sum(z*m[a][b] for z,m in zip(w,M)) for b in range(9)] for a in range(9)]
        assert definite(tot)
    return len(records)

def generate(tree,j):
    import sys,numpy as np
    sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'nine-grams'))
    from robust import leaf
    basis=[np.array(matrix(r)) for r in forms(tree,j)]
    result=[]
    combos=[(i,) for i in (0,1,2,4)]
    for i,k in [(0,1),(0,2),(1,2)]:combos.extend([(i,k),(i,~k)])
    for ir,(ray,p) in enumerate(mb.probes(j)):
        for terms in combos:
            cs=[0]*9
            for i in terms:cs[i if i>=0 else ~i]+=1 if i>=0 else -1
            if all(not c or i==p for i,c in enumerate(cs)):continue
            D,v=sides(tree,j,ray,p,cs);a=32*sum(c for c in cs if c<0);b=32*sum(c for c in cs if c>0)
            for lower in (True,False):
                l,h=(a,b+1) if lower else (a-1,b)
                best=None
                while h-l>1:
                    m=(l+h)//2;extra=np.array(matrix(form_for(D,v,lower,m,8)))
                    ws=leaf([*basis,extra])
                    if ws:best=[ir,cs,lower,m,8,ws]
                    if lower==bool(ws):l=m
                    else:h=m
                if best:result.append(best)
        print(tree,j,'probe',ir,p,len(result),flush=True)
    assert check(tree,j,result)==len(result)
    dest=Path(__file__).resolve().parent/f'ranges-{tree}-{j}.json.gz'
    dest.write_bytes(gzip.compress(json.dumps(result,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':
    import sys
    k,j=map(int,sys.argv[1:3]);mb.TREE=k
    if len(sys.argv)>3:
        rec=json.loads(gzip.decompress(Path(sys.argv[3]).read_bytes()))
        print('Verified attained range endpoints',check(k,j,rec))
    else:generate(k,j)
