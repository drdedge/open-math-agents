"""Replay the seven unconditional tree-278 support exclusions using ordinary Python."""
import json,lzma
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from basis import model,tri
from moment_base import TREE

def definite(m):
    previous=1
    for k in range(len(m)):
        pivot=m[k][k]
        assert pivot>0
        for i in range(k+1,len(m)):
            for j in range(i,len(m)):
                v,r=divmod(pivot*m[i][j]-m[i][k]*m[k][j],previous)
                assert r==0
                m[i][j]=m[j][i]=v
        previous=pivot

def gram(j,weights):
    E=[tuple(int(a==b) for a in range(9)) for b in range(9)]
    def add(a,b,x=-1):return tuple(u+x*v for u,v in zip(a,b))
    def sym(a,b):return [[a[i]*b[k]+b[i]*a[k] for k in range(9)] for i in range(9)]
    depth=[0];rows=[]
    for i,p in enumerate(TREE,1):
        depth.append(depth[p]+1)
        rows.append(sym(E[i],add(E[p],E[i])))
    for i,p in enumerate(TREE,1):
        for k,d in enumerate(depth):
            if d<depth[i]-1:rows.append(sym(E[i],add(E[i],E[k])))
            elif d==depth[i]-1 and k!=p:rows.append(sym(E[i],add(E[p],E[k])))
    rows.append(sym(E[0],tuple(-a-3*b for a,b in zip(E[0],E[j]))))
    rows.extend(sym(E[0],add(E[k],E[j])) for k in range(9) if k!=j)
    assert len(rows)==len(weights) and all(type(w)==int and w>=0 for w in weights)
    definite([[-sum(w*r[i][k] for w,r in zip(weights,rows)) for k in range(9)] for i in range(9)])

def moment(d):
    j,name=d['j'],d['name']
    keys,eq,rs,pos=model(j,name)
    rs=[dict(z) for z in sorted({tuple(sorted(r.items())) for r in rs})]
    out=[0]*(45*len(keys))
    for kind,idx,w in d['linear']:
        assert kind in (0,1) and type(idx)==int and idx>=0 and type(w)==int and (kind==0 or w>=0)
        for k,x in (eq,rs)[kind][idx].items():out[k]+=w*x
    for kind,idx,vals in d['matrices']:
        assert kind in (2,4) and type(idx)==int and idx>=0
        if kind==2:
            assert idx<len(pos)
            n=9
            def slot(a,b):return {45*k+tri.index((a,b)):v for k,v in pos[idx].items()}
        else:
            assert idx<9
            labels=[0]+[i+1 for i in (0,1,2) if i!=idx]
            n=9*len(labels)
            def slot(a,b):
                i,j=sorted((labels[a//9],labels[b//9]))
                return {45*keys.index((idx,i,j))+tri.index(tuple(sorted((a%9,b%9)))):1}
        assert len(vals)==n*(n+1)//2 and all(type(v)==int for v in vals)
        M=[[0]*n for _ in range(n)]
        v=iter(vals)
        for b in range(n):
            for a in range(b+1):
                z=next(v);M[a][b]=M[b][a]=z
                for t,c in slot(a,b).items():out[t]+=z*c*(1 if a==b else 2)
        definite(M)
    if name=='m012_cap':
        from facet_caps import residual_upper20
        gap=-residual_upper20(out,keys)
    else:gap=-out[0]-12*sum(map(abs,out[1:]))
    assert gap>0
    return gap

def main():
    d=json.loads(lzma.decompress(Path(__file__).with_name('certificates.json.xz').read_bytes()))
    assert tuple(d['tree'])==TREE and len(d['gram'])==5
    for j,w in enumerate(d['gram']):gram(j,w);print('Verified support',j,flush=True)
    assert [(z['j'],z['name']) for z in d['moments']]==[(5,'m012'),(8,'m012_cap')]
    for z in d['moments']:print('Verified support',z['j'],'with integer residual gap',moment(z),flush=True)
    print('Tree 278: seven unconditional root-support exclusions [0, 1, 2, 3, 4, 5, 8].')
if __name__=='__main__':main()
