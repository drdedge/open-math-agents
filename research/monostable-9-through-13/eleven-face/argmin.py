"""Root support and second query with all source normals at minimizing witnesses."""
from pathlib import Path
import ast
import json
from adaptive import check_pd
from shortest import constraints

def forms(d,l,k,w):
    par=list(range(d))+([l]+list(range(d+1,d+k)) if k else [])
    n=len(par)+1
    assert 0<=l<=d<=10 and 0<=k<=10-d and len(w)==d+1 and all(type(v)is int for v in w)
    j=d+k if k else l
    v=[[(i,1)] for i in range(n)]
    c=list(enumerate(w))
    rows=[(v[t],[(p,1),(t,-1)]) for t,p in enumerate(par,1)]
    rows.extend((v[t],[(a,1),(b,-1)]) for t,a,b in constraints(par))
    rows.extend((v[0],[(a,1),(d,-1)]) for a in range(n) if a!=d)
    rows.append((v[0],[(0,-1),(d,-3)]))
    rows.extend((c,[(a,1),(j,-1)]) for a in range(n) if a!=j)
    rows.extend((c,[(a,-1),(j,-3)]) for a in range(n))
    return n,rows

def verify(d,l,k,w,weights):
    n,fs=forms(d,l,k,w)
    assert len(weights)==len(fs) and all(type(v)is int and v>=0 for v in weights)
    B=[[0]*n for _ in range(n)]
    for (u,v),weight in zip(fs,weights):
        for i,a in u:
            for j,b in v:
                x=a*b*weight
                B[i][j]-=x
                B[j][i]-=x
    assert check_pd(B)

def load(db):
    path=Path(__file__).with_name('argmin_weights.json')
    if path.exists():
        for key,alts in json.loads(path.read_text()).items():
            d,w=ast.literal_eval(key)
            st=db.setdefault(d,{}).setdefault(('all',tuple(w)),set())
            for sig,weights in alts.items():
                l,k=map(int,sig.split(','))
                verify(d,l,k,w,weights)
                st.add((l,k))

if __name__=='__main__':
    import numpy as np
    from solver import solve
    path=Path('argmin_weights.json')
    data=json.loads(path.read_text()) if path.exists() else {}
    for d in range(4,11):
        eye=np.eye(d+1,dtype=int)
        dirs=[*eye]+[eye[0]+s*eye[a] for s in [1,2,-1,-2] for a in range(1,d+1)]+[eye[a]+eye[b] for a in range(1,d) for b in range(a+1,d+1)]+[sum(eye)]+[sum(eye[:a]) for a in range(3,d+1)]
        for direction in dirs:
            w=list(map(int,direction));key=str([d,w])
            if key in data:continue
            alts={}
            for l in range(d+1):
                for k in range(11-d):
                    n,fs=forms(d,l,k,w)
                    A=np.zeros((len(fs),n,n),dtype=int)
                    for index,(u,v) in enumerate(fs):
                        for i,a in u:
                            for j,b in v:
                                A[index,i,j]+=a*b
                                A[index,j,i]+=a*b
                    ws,_=solve(A,np.ones(len(A)))
                    if ws is None:continue
                    for scale in [100000,100000000]:
                        wt=list(map(int,np.rint(scale*ws)))
                        try:verify(d,l,k,w,wt)
                        except AssertionError:continue
                        alts[f'{l},{k}']=wt
                        break
            data[key]=alts
            tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':')));tmp.replace(path)
        print(d,flush=True)
