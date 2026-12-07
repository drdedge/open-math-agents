"""Continue the two original blocking chains past a removed supporting plane."""
from search import *
import sys
def solve(d,seed):
    ids=np.delete(np.arange(14),d); base=N[ids].copy()
    parent=score(N,True).argmax(1)
    stable=10
    if d==stable: return
    child=np.where(ids!=stable)[0]
    pa=np.array([np.where(ids==(parent[d] if parent[i]==d else parent[i]))[0][0] for i in ids[child]])
    root=list(ids).index(stable)
    scale=np.tile([.08,.22,.22],(13,1))
    path=Path(__file__).parent/f'tree{d}.json'
    best=-10
    def planes(x):return base+scale*x[:-1].reshape(-1,3)
    def gaps(x):
        try:
            g=score(planes(x),True)
            return np.r_[g[child,pa],-g[root].max()]
        except (ValueError,QhullError):return np.full(13,-2.)
    def save(x):
        nonlocal best
        m=min(gaps(x))
        if m>best:
            best=m
            path.write_text(json.dumps(dict(drop=d,margin=m,planes=planes(x).tolist())))
        return m
    x=np.zeros(40)
    if path.exists():
        j=json.loads(path.read_text());x[:-1]=((np.array(j['planes'])-base)/scale).ravel();best=j['margin']
    if seed:
        x[:-1]+=np.random.default_rng(seed+d).normal(0,.025,39)
    x[-1]=min(gaps(x))
    for penalty in (.02,.0005,.00002):
        old=x[:-1].copy()
        res=minimize(lambda y:-y[-1]+penalty*np.sum((y[:-1]-old)**2),x,method='SLSQP',constraints=[dict(type='ineq',fun=lambda y:gaps(y)-y[-1])],bounds=[(-2,2)]*39+[(-2,.002)],callback=save,options=dict(maxiter=80,ftol=1e-10))
        x=res.x
        if best>1e-6:break
    print(d,seed,best,flush=True)
if __name__=='__main__':
    for seed in range(2):
        for d in map(int,sys.argv[1:]):solve(d,seed)
