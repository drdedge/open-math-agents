"""Round a strictly feasible relaxation point to exactly feasible integer blocks."""
from pathlib import Path
import json,gzip,sys
from verify_cap import N,D,pairs,col,forms,definite
from functools import cache
ROOT=Path(__file__).resolve().parent
@cache
def tests(tree):
    return [[v*(1+(a!=b)) for v,(a,b) in zip(r,pairs)]for r in forms(tree,-1)]
def valid(X,src,p):
    fs=tests(tuple(p))
    def cone(G):
        assert len(G)==D and all(type(v)is int for v in G) and definite(G)
        assert all(sum(x*y for x,y in zip(f,G))>0 for f in fs)
    cone(X);assert len(src)==10
    for h,blocks in enumerate(src):
        ks=[i for i in range(N)if i!=h]
        assert len(blocks)==len(ks) and [sum(t)for t in zip(*blocks)]==X
        assert all(X[col(h,a)]+3*sum(B[col(a,k)]for B,k in zip(blocks,ks))==0 for a in range(N))
        for b in blocks:
            cone(b);cone([10*x-27*v for x,v in zip(X,b)])
def round_blocks(z,tree,scale=10**12):
    import numpy as np
    from lifted_search import rows
    block,_=rows(range(N),True)
    z=z/z[0,0];X=(3*np.rint(z[0]*scale/3)).astype('int64').tolist()
    ans=[]
    for h in range(N):
        ks=[i for i in range(N)if i!=h];l,m=ks[-2:]
        bs={k:np.rint(z[block[h,k]]*scale).astype('int64').tolist()for k in ks}
        bs[l]=[x-sum(bs[k][t]for k in ks if k!=l)for t,x in enumerate(X)]
        r=[-X[col(h,a)]//3-sum(bs[k][col(a,k)]for k in ks)for a in range(N)]
        corr=[0]*D
        for a in range(N):
            if a!=l:corr[col(a,m)]=r[a]
        corr[col(l,l)]=-r[l]
        for t,v in enumerate(corr):bs[m][t]+=v;bs[l][t]-=v
        ans.append([bs[k]for k in ks])
    valid(X,ans,tree);return [X,ans]
if __name__=='__main__':
    d=json.loads((ROOT/'targets.json').read_bytes())
    if sys.argv[1]=='check':
        for f in sorted((ROOT/'all-primal').glob('*.gz')):
            p,x,bs=json.loads(gzip.decompress(f.read_bytes()));assert p==d[f.stem];valid(x,bs,p);print(f.stem,'all 10 sources verified')
    else:
        import numpy as np
        from lifted_search import solve
        for k in sys.argv[1:]:
            p=d[k];f=ROOT/'all-primal'/f'{k}.gz'
            if f.exists():continue
            z=solve(p,-1,list(range(N)),True)
            if isinstance(z,dict):
                print('DUAL',k,flush=True);f=ROOT/f'cert-{k}--1-0123456789.json.gz';z['parents']=p;f.write_bytes(gzip.compress(json.dumps(z).encode()));continue
            if z is None:continue
            for t in(10**9,10**12,10**15):
                try:x,bs=round_blocks(z,p,t);break
                except AssertionError:continue
            else:
                np.save(ROOT/f'primal-candidate-{k}.npy',z);print('failed rounding',k,flush=True);continue
            f.write_bytes(gzip.compress(json.dumps([p,x,bs],separators=(',',':')).encode(),mtime=0));print('EXACT',k,flush=True)
