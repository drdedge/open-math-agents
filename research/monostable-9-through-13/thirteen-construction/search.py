"""Optimize strict face stability margins after deleting one Reshetov plane."""
import argparse
import json
from pathlib import Path
import numpy as np
from scipy.spatial import ConvexHull,QhullError
from scipy.optimize import minimize
N=np.array([(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)],float)/300
def score(p, full=False):
    dual=p/(p*p).sum(1)[:,None]
    hull=ConvexHull(dual)
    if max(hull.equations[:,-1])>=0 or len(hull.vertices)!=len(p):
        raise ValueError()
    v=-hull.equations[:,:3]/hull.equations[:,3:]
    tri=v[ConvexHull(v).simplices]
    w=abs(np.linalg.det(tri))
    c=w@tri.sum(1)/(4*w.sum())
    foot=c+(1-dual@c)[:,None]*p
    gaps=foot@dual.T-1
    np.fill_diagonal(gaps,-np.inf)
    return gaps if full else gaps.max(1)
def run(drop,stable,steps=200):
    base=np.delete(N,drop,axis=0)
    mask=np.arange(len(base))!=stable
    def cons(x):
        try:
            g=score(base+x[:-1].reshape(-1,3))
            return np.where(mask,g,-g)-x[-1]
        except (ValueError,QhullError):
            return np.full(len(base),-1.)
    best=[-np.inf]
    path=Path(__file__).parent/f'drop{drop}-stable{stable}.json'
    def save(x):
        m=min(cons(x)+x[-1])
        if m>best[0]:
            best[0]=m
            path.write_text(json.dumps(dict(drop=drop,stable=stable,margin=m,planes=(base+x[:-1].reshape(-1,3)).tolist())))
        return m
    x=np.zeros(base.size+1)
    if path.exists():
        x[:-1]=(np.array(json.loads(path.read_text())['planes'])-base).ravel()
    x[-1]=save(x)
    res=minimize(lambda x:-x[-1],x,method='SLSQP',constraints=[dict(type='ineq',fun=cons)],bounds=[(-.2,.2)]*base.size+[(-1,.001)],callback=save,options=dict(maxiter=steps,ftol=1e-11))
    print(drop,stable,best,flush=True)
if __name__=='__main__':
    import sys
    ranks=[]
    for d in range(14):
        try:
            g=score(np.delete(N,d,axis=0))
            for s in range(13):
                m=np.where(np.arange(13)!=s,g,-g).min()
                ranks.append((m,d,s))
        except (QhullError,ValueError):
            pass
    for m,d,s in sorted(ranks,reverse=True)[:int(sys.argv[1])]:
        print('start',m,d,s,flush=True)
        run(d,s,int(sys.argv[2]))
