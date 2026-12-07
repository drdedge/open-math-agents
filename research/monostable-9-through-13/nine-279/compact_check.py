"""Check integer dual matrices and linear multipliers."""
import gzip,json,sys
from pathlib import Path
from basis import model,tri
from check import definite
from continuous_cones import cones
def blocks(keys,j,name):
    return cones(keys,list(map(int,name.split('_')[0][1:])),j) if name.endswith(('_c','_t')) else []
def slots(keys,pos,name,kind,index,local=()):
    if kind==5:
        assert 0<=index<len(local)
        block=local[index]
        return len(block),lambda a,b:block[a][b]

    if kind==2:
        assert index<len(pos)
        return 9,lambda a,b:{45*k+tri.index((a,b)):c for k,c in pos[index].items()}
    if kind==3:
        face,h=[(k,h) for h in map(int,name.split('_')[0][1:]) for k in range(9) if k!=h][index]
        block=[[keys.index((face,0,0)),keys.index((face,0,h+1))],[keys.index((face,0,h+1)),keys.index((face,h+1,h+1))]]
    elif kind==4:
        assert name.startswith('m') and index<9
        ds=[0]+[h+1 for h in map(int,name.split('_')[0][1:]) if h!=index]
        block=[[keys.index((index,min(a,b),max(a,b))) for b in ds] for a in ds]
    else:raise ValueError('invalid cone')
    return len(block)*9,lambda a,b:{45*block[a//9][b//9]+tri.index(tuple(sorted((a%9,b%9)))):1}
def verify(data):
    j,name=data['j'],data['name']
    keys,eq,rs,pos=model(j,name)
    rs=[dict(r) for r in sorted(set(tuple(sorted(r.items())) for r in rs))]
    local=blocks(keys,j,name)
    accu=[0]*(45*len(keys))
    for k,i,w in data['linear']:
        assert k in (0,1) and i>=0 and type(w)==int and (k==0 or w>=0)
        for t,z in (eq,rs)[k][i].items():accu[t]+=w*z
    for kind,i,vals in data['matrices']:
        assert i>=0
        n,slot=slots(keys,pos,name,kind,i,local)
        assert len(vals)==n*(n+1)//2 and all(type(v)==int for v in vals)
        M=[[0]*n for _ in range(n)]
        v=iter(vals)
        for b in range(n):
            for a in range(b+1):
                z=next(v);M[a][b]=M[b][a]=z
                for t,c in slot(a,b).items():accu[t]+=c*z*(1 if a==b else 2)
        assert definite(M)
    gap=-accu[0]-12*sum(map(abs,accu[1:]));assert gap>0
    print('verified branch',j,name,'residual gap',gap,flush=True)
if __name__=='__main__':
    for f in sys.argv[1:]:verify(json.loads(gzip.decompress(Path(f).read_bytes())))
