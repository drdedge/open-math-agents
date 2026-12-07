"""Compress verified integer rank-one terms to smaller verified integer positive definite matrices."""
from compact_check import *
import numpy as np,math
def compact(file):
    data=json.loads(gzip.decompress(Path(file).read_bytes()))
    name,j=data['name'],data['j'];keys,eq,rs,pos=model(j,name)
    local=blocks(keys,j,name)
    linear=[];matrices={};maps={}
    for w,kind,i,*v in data['terms']:
        if kind<=1:
            linear.append((kind,i,w));continue
        key=(kind,i)
        if key not in matrices:
            n,sl=slots(keys,pos,name,kind,i,local)
            maps[key]=[(a,b,sl(a,b)) for b in range(n) for a in range(b+1)]
            matrices[key]=np.zeros((n,n))
        direction=v[0];r={}
        for a,b,sl in maps[key]:
            z=direction[a]*direction[b]*(1 if a==b else 2)
            for k,c in sl.items():r[k]=r.get(k,0)+z*c
        div=math.gcd(*r.values());arr=np.array(direction,float)
        matrices[key]+=(w/(10**55*div))*np.outer(arr,arr)
    for scale in (10**10,10**12,10**14):
        c=dict(j=j,name=name,linear=[],matrices=[])
        for kind,i,w in linear:
            z=round(w*scale/10**55)
            if z:c['linear'].append([kind,i,z])
        for (kind,i),m in matrices.items():
            n=len(m);val=np.rint(m*scale).astype('int64')
            val+=np.eye(n,dtype='int64')*n
            c['matrices'].append([kind,i,[int(val[a,b]) for b in range(n) for a in range(b+1)]])
        try:verify(c)
        except AssertionError:continue
        Path(f'compact-data/compact-{j}.json.gz').write_bytes(gzip.compress(json.dumps(c,separators=(',',':')).encode(),mtime=0));return
    raise ValueError('compression failed')
if __name__=='__main__':
    for f in sys.argv[1:]:compact(f)
