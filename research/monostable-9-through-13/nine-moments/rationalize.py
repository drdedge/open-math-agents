from fractions import Fraction as F
from math import lcm
from check import *
import numpy as np
from scipy.linalg import eigvalsh
def convert(idx,j,name,local=False):
    import moment_base
    moment_base.TREE=idx
    prefix="local-" if local else ""
    x=np.load(f'{prefix}candidate-{idx}-{name}-{j}.npz')['xs'].flatten()
    keys,eq,rs,pos=model(j,name)
    def directional(row):return sum(v*x[k] for k,v in row.items())
    print('raw min row',min(map(directional,rs)),'max eq',max(map(abs,map(directional,eq))))
    blocks=[]
    for h in pos:
        a=np.zeros((9,9))
        for z,(i,k) in enumerate(tri):a[i,k]=a[k,i]=sum(w*x[45*t+z] for t,w in h.items())
        blocks.append(eigvalsh(a)[0])
    print('eig min',min(blocks),'negative',sum(d<0 for d in blocks),flush=True)
    piv={}
    for r in [{0:1},*eq]:
        v={i:F(y) for i,y in r.items()};v[-1]=F(int(r=={0:1}))
        while True:
            ks=[k for k,w in v.items() if w and k>=0]
            if not ks:
                assert v[-1]==0;break
            k=min(ks)
            if k not in piv:
                piv[k]={i:w/v[k] for i,w in v.items() if w};break
            f=v[k]
            for i,w in piv[k].items():v[i]=v.get(i,0)-f*w
    q=[F(round(float(t)*10**14),10**14) for t in x]
    for k,r in sorted(piv.items(),reverse=True):
        q[k]=r.get(-1,0)-sum(w*q[i] for i,w in r.items() if i not in (-1,k))
    den=lcm(*(w.denominator for w in q));data=dict(tree=idx,j=j,name=name,local=local,denominator=den,numerators=[int(w*den) for w in q])
    check(data)
    Path(f'{prefix}barrier-{idx}-{name}-{j}.json.gz').write_bytes(gzip.compress(json.dumps(data).encode(),mtime=0))
if __name__=='__main__':convert(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3],len(sys.argv)>4)
