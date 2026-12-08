"""Unrestricted lifted SDP using shared pair and triple source masses."""
from pathlib import Path
import gzip,json,sys,time
from fractions import Fraction as F
BASE=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(BASE/'ten-physical-roots/model'))
import focused as f
from cov import raw
from primitives import forms
def model(tree,j,k,gradient=False):
    p=f.trees[tree]; ls=(0,2,3,k); n=55; E=[]; R=[]; C=[]
    X=[f.coord(t) for t in range(55)]
    forms0=[{t:z*(1+(a!=b)) for t,(z,(a,b)) in enumerate(zip(form,f.pairs)) if z} for form in forms(p,j)]
    def fresh():
        nonlocal n
        mat=[f.coord(n+t) for t in range(55)];n+=55
        return mat
    def lin(*terms):
        return [raw(*[(scale,mat[t])for scale,mat in terms])for t in range(55)]
    def local(mat):
        C.append((10,mat))
        R.extend(raw(*[(z,mat[t])for t,z in form.items()])for form in forms0)
    R.extend(forms0)
    groups={}
    for i in (-1,*ls):
        mats={}
        for h in range(10):
            if h==i:continue
            a=fresh();mats[h]=a;local(a)
            if i<0:local(lin((1,X),(-4,a)))
            else:
                local(lin((10,X),(-27,a)))
                local(lin((4,groups[-1][h]),(-1,a)))
                R.append(raw((16,X[0]),(-25,groups[-1][h][0]),(-25,a[0])))
        groups[i]=mats
        E.extend(lin((-1,X),*[(1,a)for a in mats.values()]))
        for t in range(10):
            E.append(raw(*([(1,X[f.col(t,i)])] if i>=0 else []),*[(3 if i>=0 else 1,mat[f.col(t,h)])for h,mat in mats.items()]))
    for inds,den in [((0,3),3),((0,2,k),9)]:
        commons={}
        for h in range(10):
            if h in inds:continue
            mat=fresh(); commons[h]=mat;local(mat)
            for i in inds:local(lin((1,groups[i][h]),(-1,mat)))
        surplus=lin((-1,X),*[(den,mat)for mat in commons.values()])
        if not gradient:
            E.extend(surplus)
            continue
        local(surplus)
        probs={}
        for i in inds[:-1]:
            probs[i]=fresh()
        probs[inds[-1]]=lin((1,X),*[(-1,a)for a in probs.values()])
        for mat in probs.values():
            if len(inds)==2:local(lin((64,mat),(-27,X)))
            else:local(mat)
        E.extend(raw(*[(3,mat[f.col(t,h)])for h,mat in commons.items()],
                     *[(1,mat[f.col(t,i)])for i,mat in probs.items()])for t in range(10))
    for facet in (0,2,3,k):
        commons={}
        for h in range(10):
            if h==facet:continue
            c=fresh(); commons[h]=c;local(c)
            local(lin((1,groups[-1][h]),(-1,c)))
            local(lin((1,groups[facet][h]),(-1,c)))
            local(lin((4,c),(-1,groups[facet][h])))
        local(lin((-37,X),*[(64,c) for c in commons.values()]))
        prob=fresh();local(lin((64,prob),(-27,X)));local(lin((37,X),(-64,prob)))
        E.extend(raw((1,prob[f.col(t,facet)]),*[(3,c[f.col(t,h)]) for h,c in commons.items()]) for t in range(10))
    paths=f.B.paths(p)
    rays=[(0,0,1)]+([(0,j,-1)] if j>=0 else [])+[(i,p[i-1],1)for i in range(1,10)if all(len(q)<len(paths[i]) or i in q for q in paths)]
    for a,h,sg in rays:
        for i in ls:
            d=f.col(a,h); mu=groups[i][h][d] if h!=i else {}; H=groups[-1][h]
            for aa,bb,cc in ((3,-1,1),(-3,9,-1)):
                R.append(raw((aa*sg,mu),(bb*sg,H[d]),(cc*sg,H[f.col(a,i)])))
    return n,E,R,[],C
if __name__=='__main__':
    for spec in sys.argv[1:]:
        t,j,k=map(int,spec.split(','));m=model(t,j,k,True)
        print('start',spec,m[0],len(m[2]),len(m[-1]),flush=True)
        result=f.search(m)
        print('finish',spec,'verified' if result else 'no exact exclusion',flush=True)
        if result:
            assert f.certify(m,result)
            Path(__file__).with_name('gradient-dual-'+spec+'.json.gz').write_bytes(gzip.compress(json.dumps(result).encode()))
