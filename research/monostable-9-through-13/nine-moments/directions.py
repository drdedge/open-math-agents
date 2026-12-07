"""Find a common support split against all lifted Gram blocks of a candidate."""
import numpy as np
from scipy.optimize import linprog
from pathlib import Path
import sys
from basis import model,tri
import moment_base as mb
def score(idx,j,name):
    mb.TREE=idx
    keys,eq,rows,pos=model(j,name)
    path=next(Path('.').glob(f'*candidate-{idx}-{name}-{j}.npz'))
    x=np.load(path)['xs']
    R=np.array([[sum(w*x[k,t]for k,w in h.items())for t in range(45)]for h in pos])
    R=R[R[:,0]>1e-6]
    R/=R[:,[0]]
    M=np.zeros((len(R),9,9))
    for t,(a,b)in enumerate(tri):M[:,a,b]=M[:,b,a]=R[:,t]
    best=(-1,None)
    for i in range(9):
        # U[h,k,m] is the coefficient of c_m on branch k.
        U=M[:,:,i][:,None,:]+3*M
        d0=np.eye(9).tolist()+(-np.eye(9)).tolist()
        for c in d0:
            c=np.array(c)
            for _ in range(3):
                vals=U@c
                sel=vals.argmax(axis=0)
                T=U[sel,np.arange(9)]
                r=linprog(np.r_[np.zeros(9),-1],A_ub=np.c_[-T,np.ones(9)],b_ub=np.zeros(9),bounds=[(-1,1)]*9+[(None,None)],method='highs',options={'threads':1})
                if not r.success:break
                c=r.x[:-1]
                for scale in (2,4,8):
                    v=np.rint(scale*c).astype(int)
                    val=np.min(np.max(U@v,axis=0))/scale
                    if val>best[0]:best=(val,(i,v.tolist()))
    return best
if __name__=='__main__':
    print(score(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3]))
