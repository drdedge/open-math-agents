from pathlib import Path
import gzip,json,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'ten-physical-roots/model'))
import focused as f
from cov import raw
from rules import combine,envelope
from primitives import forms,sym,unit
def model(j,k,labels=(0,3),extra=()):
    tree=f.trees[718]; order=(j,k,*extra)
    assert len(set(order))==len(order)
    n,E,R,G,C=f.model(tree,j,labels)
    ax=[sym(unit[0],u)for u in unit]
    new=[]
    for idx,h in enumerate(order[1:],1):
        new.extend(combine((1,ax[q]),(-1,ax[h]))for q in range(10)if q not in order[:idx+1])
    for h in range(10):
        low=([i for i in order if i!=h]+[order[-1]]*3)[:3]
        new.append(combine((-9,ax[h]),*[(v,ax[q])for v,q in zip((-10,-10,-7),low)]))
    fs=[{t:z*(1+(a!=b))for t,(z,(a,b))in enumerate(zip(m,f.pairs))if z} for m in new]
    X=[f.coord(i)for i in range(55)]
    for A in [X,*[A for d,A in C]]:
        for row in fs:R.append(raw(*[(c,A[t])for t,c in row.items()]))
    return n,E,R,G,C

if __name__=='__main__':
    for order in sys.argv[1:]:
        j,k,*extra=map(int,order)
        m=model(j,k,extra=extra)
        print('start',order,flush=True);z=f.search(m)
        print('finish',order,bool(z),flush=True)
        if z:Path(__file__).with_name('cert-'+order+'.json.gz').write_bytes(gzip.compress(json.dumps(z).encode()))
