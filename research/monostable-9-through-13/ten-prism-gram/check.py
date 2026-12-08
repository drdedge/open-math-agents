from pathlib import Path
from functools import cache
from itertools import combinations
from fractions import Fraction as F
import gzip,json,sys
HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent
sys.path[:0]=[str(HERE),str(RESEARCH/'ten-gram-supports')]
from rules import paths,sym,unit,combine,shape_rows
from primitives import pairs
from angle_bound import cosine
from planar import planar_rows
def branches(p):
    ps=paths(p);deep=[i for i,q in enumerate(ps)if len(q)>7]
    for u,v in combinations(range(1,10),2):
        if u in ps[v] or v in ps[u]:continue
        for j in deep:
            if j in (u,v) and not any(t not in (u,v) for t in deep):continue
            yield u,v,j

@cache
def base(p,j):
    return [*shape_rows(p,j),combine((-1,sym(unit[0],unit[0])),(-2,sym(unit[0],unit[j])))]

def rows(p,u,v,j):
    old=base(p,j);ps=paths(p)
    # In the base polygon's polar, the root source lies opposite the lateral hull.
    lat=[i for i in range(10) if i not in (u,v)]
    deep=[i for i in lat if len(ps[i])>7]
    if len(deep)==1:old=old+[combine((-1,sym(unit[0],unit[0])),(-2,sym(unit[0],unit[deep[0]])))]
    return old

def reduced(fs,u,v):
    keep=[i for i in range(10) if i!=v];idx={a:i for i,a in enumerate(keep)}
    pair=[(a,b)for b in range(9)for a in range(b+1)]
    loc={x:n for n,x in enumerate(pair)}
    M=[]
    for a,b in pairs:
        i=idx[u if a==v else a];j=idx[u if b==v else b]
        fac=(-1 if (a==v)^(b==v) else 1)*(2 if a!=b and i==j else 1)
        M.append((loc[tuple(sorted((i,j)))],fac))
    ans=[]
    for row in fs:
        r=[0]*45
        for val,(i,s) in zip(row,M):r[i]+=s*val
        ans.append(r)
    return ans

def definite(pack):
    a=[[pack[max(i,j)*(max(i,j)+1)//2+min(i,j)]for j in range(9)]for i in range(9)]
    last=1
    for t in range(9):
        d=a[t][t]
        if d<=0:return False
        for i in range(t+1,9):
            for j in range(t+1,9):a[i][j]=(d*a[i][j]-a[i][t]*a[t][j])//last
        last=d
    return True

def check(fs,w):
    assert w and all(type(i)==type(y)==int and 0<=i<len(fs) and y>0 for i,y in w)
    return definite([-sum(y*fs[i][t]for i,y in w) for t in range(45)])

def col(i,j):
    a,b=sorted((i,j));return b*(b+1)//2+a
def model(u,v,ls):
    coord=[a for a in range(10) if a!=v];lat=[a for a in coord if a!=u];eq=[];off=1
    for h in ls:
        ks=[a for a in lat if a!=h];B={k:off+i for i,k in enumerate(ks)};off+=len(ks)
        for k in ks:
            for t in range(45):
                eq.append({t:-3 if h==-1 else -5,45*B[k]+t:8 if h==-1 else 9,45*off+t:1})
            off+=1
        for t in range(45):eq.append({t:-1}|{45*b+t:1 for b in B.values()})
        for i in range(9):
            r={} if h==-1 else {col(i,coord.index(h)):1}
            for k in ks:r[45*B[k]+col(i,coord.index(k))]=1 if h==-1 else 2
            eq.append(r)
    return off,eq
def replay(fs,u,v,ls,rec):
    B,eq=model(u,v,ls)
    assert len(rec['weights'])==B and len(rec['eq'])==len(eq)
    mats=[]
    for ww in rec['weights']:
        a=[0]*45
        for i,y in ww:
            assert type(i)==type(y)==int and y>0 and 0<=i<len(fs)
            for t,x in enumerate(fs[i]):a[t]-=2*y*x
        mats.append(a)
    for r,y in zip(eq,rec['eq']):
        assert type(y)==int
        for z,q in r.items():
            b,t=divmod(z,45);mats[b][t]-=y*q*(1+(t in (0,2,5,9,14,20,27,35,44)))
    return all(definite(a)for a in mats)

def read(folder,k):
    f=HERE/folder/(k+'.gz')
    return json.loads(gzip.decompress(f.read_bytes())) if f.exists() else {}

def main():
    assert __debug__
    m=RESEARCH/'ten-all-source';targets=json.loads((m/'targets.json').read_bytes())
    targets={k:tuple(p) for k,p in targets.items() if not (m/f'cert-{k}--1-0123456789.json.gz').exists()}
    assert len(targets)==49
    assert all(cosine(F(180,d+1))[1]**(d+1)<F(1,2)for d in range(1,7))
    short=[];full=[];left={};counts=[0]*3
    for k,p in targets.items():
        if max(map(len,paths(p)))<=7:short.append(int(k))
        c1,c2,c3=read('certs',k),read('certs2',k),read('certs3',k)
        ls=read('lift-sm',k)
        unresolved=[]
        for u,v,j in branches(p):
            key=f'{u}-{v}-{j}'
            fs=rows(p,u,v,j)
            if key in c1:
                assert check(reduced(fs,u,v),c1[key]);counts[0]+=1;continue
            fs=fs+planar_rows(p,u,v,j)
            if key in c2:
                assert check(reduced(fs,u,v),c2[key]);counts[1]+=1;continue
            for s,parent in enumerate(p,1):
                if parent not in (u,v):continue
                from primitives import linear
                t=f'{key}-{s}'
                extra=[sym(unit[s],linear((1,unit[s]),(-1,unit[i]))) for i in range(10)if i not in (u,v,s)]
                G=reduced(fs+extra,u,v)
                if t in c3:assert check(G,c3[t]);continue
                if t in ls:
                    assert replay(G,u,v,[s,-1],ls[t]);counts[2]+=1;continue
                unresolved.append(t)
        if unresolved:left[k]=unresolved
        else:full.append(int(k))
    print('Centroidal asymmetry at most two, excluded:',len(short),short)
    print('Individual verified duals by stage:',counts)
    print('Prism trees excluded:',len(full),full)
    print('Remaining trees for these Gram checks:',sorted(map(int,left)))
    assert len(short)==25 and len(full)>=40

if __name__=='__main__':main()
