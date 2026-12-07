"""Select and regenerate exact valid inequalities implied by the facet matrix identity."""
from itertools import combinations
def cut(keys,slack,J,K):
    # 20 * [B S(J,K)+3(3-S(K,i)) -4H(J)+S(J,i)], B=41/20.
    pos={tuple(k):i for i,k in enumerate(keys)}
    def loc(j,a):return None if a==j else pos[j,0,a+1]
    z={0:180}
    def add(i,s):
        if i is not None:z[i]=z.get(i,0)+s
    for j in J:
        add(pos[j,0,0],-80)
        add(loc(j,slack),20)
        for k in K:add(loc(j,k),41)
    for k in K:add(loc(k,slack),-60)
    return {k:v for k,v in z.items() if v}
def separate(keys, X, labels):
    import numpy as np
    pos={tuple(k):i for i,k in enumerate(keys)}
    Js=np.array([[int(bool(mask&(1<<j))) for j in range(9)] for mask in range(1,511)])
    dirs=[np.eye(9)[i] for i in range(9)]
    dirs.extend(np.eye(9)[i]+s*np.eye(9)[j] for i,j in combinations(range(9),2) for s in (1,-1))
    best={}
    for v in dirs:
        w=np.array([v[i]*v[j]*(1 if i==j else 2) for i in range(9) for j in range(i,9)])
        y=X@w
        h=np.array([y[pos[j,0,0]] for j in range(9)])
        s=np.array([[y[pos[j,0,k+1]] if k!=j else 0 for k in labels] for j in range(9)])
        sj=Js@s; hj=Js@h
        for b,i in enumerate(labels):
            costs=41*sj-60*s[list(labels),b]
            residual=180*y[0]-80*hj+20*sj[:,b]+np.minimum(0,costs).sum(axis=1)
            for ix in np.argsort(residual)[:2]:
                J=tuple(np.nonzero(Js[ix])[0].tolist());K=tuple(k for k,vv in zip(labels,costs[ix]) if vv<0)
                spec=(i,J,K)
                best[spec]=min(best.get(spec,float('inf')),float(residual[ix])/(20*np.dot(v,v)))
    return sorted((v,s) for s,v in best.items())
def complete_screen(keys,X,labels,forms):
    import numpy as np
    pos={tuple(k):i for i,k in enumerate(keys)}
    Js=np.asarray([[int(bool(mask&(1<<j))) for j in range(9)] for mask in range(1,511)])
    h=np.asarray([X[pos[j,0,0]] for j in range(9)])
    s=np.asarray([[X[pos[j,0,k+1]] if k!=j else np.zeros(45) for k in labels] for j in range(9)])
    sj=(Js@s.reshape(9,-1)).reshape(len(Js),len(labels),45);hj=Js@h
    ff=np.asarray([[r.get(i,0) for i in range(45)] for r in forms],dtype=float)
    ff/=np.maximum(1,np.abs(ff).sum(axis=1))[:,None]
    tri=np.triu_indices(9);best=[]
    for b,i in enumerate(labels):
        for n in range(1,len(labels)+1):
            for K in combinations(range(len(labels)),n):
                val=180*X[0]-80*hj+20*sj[:,b]+41*sj[:,K,:].sum(axis=1)-60*s[[labels[k] for k in K],b,:].sum(axis=0)
                a=np.empty((len(Js),9,9));a[:,tri[0],tri[1]]=val;a[:,tri[1],tri[0]]=val
                ev=np.linalg.eigvalsh(a)[:,0];vv=np.min(val@ff.T,axis=1)
                score=np.minimum(ev,vv)/20
                for j in np.argsort(score)[:8]:
                    best.append((float(score[j]),(i,tuple(np.flatnonzero(Js[j]).tolist()),tuple(labels[k] for k in K))))
    return sorted(best)
