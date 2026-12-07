import sys,numpy as np, json
from pathlib import Path
from basis import model,tri
from pyramid4 import options,scalar
import moment_base
def audit(k,j,name):
    moment_base.TREE=k
    keys,_,_,_=model(j,name)
    fn=next(Path('.').glob(f'*candidate-{k}-{name}-{j}.npz'))
    x=np.load(fn)['xs']
    X=np.empty((len(x),9,9))
    for a,(i,z)in enumerate(tri):X[:,i,z]=X[:,z,i]=x[:,a]
    from scipy.linalg import eigh
    lam,U=np.linalg.eigh(X[0]);L=(U/np.sqrt(lam)).T
    X=L[None]@X@L.T[None]
    best={}
    for spec in options(keys):
        h=scalar(keys,spec);M=sum(v*X[t]for t,v in h.items())/max(abs(t)for t in h.values())
        v=np.linalg.eigvalsh(M)[0];key=tuple(spec[:2]+spec[4:])
        if v<0 and (key not in best or best[key][0]>v):best[key]=(float(v),spec)
    return sorted(best.values())
if __name__=='__main__':
    k,j,name=int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]
    results=audit(k,j,name)
    print(k,j,name,results[:20])
    if results:Path(f'cut4-{k}-{j}-{name}.json').write_text(json.dumps([s for v,s in results]))
