"""Try spanning trees of blockers with perturbed initial edge weights."""
from search import *
rng=np.random.default_rng(901)
best=-1e3
pool=[start]
for k in range(260):
    x=pool[rng.integers(len(pool))].copy()
    _,_,a,_=assess(x)
    root=[7,9,10,6,12][k%5]
    ix=np.delete(np.arange(13),root)
    weights=a+rng.normal(size=a.shape)*[0,.005,.025,.1][(k//5)%4]
    parents={}
    reached=[root]
    while len(reached)<13:
        choices=[(weights[i,j],i,j) for i in ix if i not in parents for j in reached]
        _,i,j=max(choices)
        parents[i]=j
        reached.append(i)
    b=np.array([parents[i] for i in ix])
    y=run(x,b,ix)
    sc,r,mat,valid=assess(y)
    p=y[:24].reshape(12,2)
    winding=np.unwrap(np.angle((p[:,0]+1j*p[:,1])[[*range(12),0]]))
    if valid>0 and abs(winding[-1]-winding[0]+2*np.pi)<1e-5 and sc>best:
        best=sc
        pool.append(y)
        print(k,sc,r,valid,flush=True)
        (folder/'tree-best.json').write_text(json.dumps(dict(iteration=k,score=sc,x=y.tolist(),root=int(root),blockers=b.tolist()),indent=2)+'\n')
    if best>1e-8:break
