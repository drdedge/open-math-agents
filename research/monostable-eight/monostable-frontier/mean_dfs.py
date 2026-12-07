import json,sys,math,gzip,hashlib,time,importlib.util
from pathlib import Path
from fractions import Fraction as Q
import numpy as np
import mean_model as s
def as_matrix(v):
    M=np.zeros((8,8))
    for (a,b),z in zip(s.tri,v):M[a,b]=M[b,a]=z
    return M
def split(cand,path):
    xs={tuple(key):as_matrix(v)for key,v in zip(cand['keys'],cand['candidate'])}
    best=None
    def strength(forms):
        return max(-np.linalg.eigvalsh(r)[0] for r in forms)
    for (k,*rest),H in xs.items():
        if type(k)is not int or rest!=[0,0] or H[0,0]<0.001:continue
        for a in map(int,s.name[1:]):
            if k==a:continue
            i=a+1; S=xs[k,0,i];T=xs[k,i,i]
            lower=max([0.]+[num/den for kk,aa,num,den,sign in path if (kk,aa,sign)==(k,a,1)])
            upper=min([4.]+[num/den for kk,aa,num,den,sign in path if (kk,aa,sign)==(k,a,-1)])
            if upper-lower<.02:continue
            for t in np.linspace(lower,upper,18)[1:-1]:
                q=Q(float(t)).limit_denominator(64)
                if not lower<float(q)<upper:continue
                u=float(q)
                left=strength((u*H-S,1.5*u*S-T))
                right=strength((S-u*H,1.5*(4-u)*(4*H-S)-(16*H-8*S+T)))
                # Normalize to X scale; weigh the harder child most strongly.
                val=min(left,right)*(1 if min(left,right)>0 else 2)
                if best is None or val>best[0]:best=(val,k,a,q)
    if best is None:return None
    _,k,a,q=best
    return [k,a,q.numerator,q.denominator]
def run(j,h,name,budget):
    s.HIGH=h;s.name=name
    basedir=Path(f'astra-meantree-{j}-{h}-{name}');basedir.mkdir(exist_ok=True)
    queue=[[]];count=0
    while queue and count<budget:
        path=queue.pop(0)
        ck=basedir/(hashlib.sha256(json.dumps(path).encode()).hexdigest()[:20])
        cert=ck.with_suffix('.gz');bran=ck.with_suffix('.json')
        if cert.exists():continue
        if bran.exists():row=json.loads(bran.read_text())
        else:
            s.MEANS=path
            data=s.experiment(108,[[0,j]],first=False,full=False)
            count+=1
            if not data:
                print('UNRESOLVED',path,flush=True);return
            if 'dual' in data:
                cert.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),compresslevel=1,mtime=0))
                print('exact leaf',len(path),len(data['dual']),str(ck),flush=True);continue
            row=split(data,path)
            if row is None:print('no split',path,flush=True);return
            bran.write_text(json.dumps(row));print('mean split',len(path),path,'at',row,flush=True)
        queue.extend([path+[[*row,sign]]for sign in (-1,1)])
    print('remaining',len(queue),'new nodes',count,flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
