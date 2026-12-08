"""Condition the facet mass and slack first moments on a ranked root prefix."""
import math,sys,json,gzip
from pathlib import Path
from lifted_ranges import cuts,get
from verify_cap import forms,unit
from verify_cap import pairs,definite,col,N,D
from geometry import geometry
from functools import cache
def add(*terms):
    out={}
    for c,f in terms:
        for k,v in f.items():out[k]=out.get(k,0)+c*v
    return {k:v for k,v in out.items() if v}
def product(h,f):return {i*D+j:x*y for i,x in h.items() for j,y in f.items() if x*y}
def mono(i,j,v=1):return {col(i,j):v}
@cache
def model(ix,o,ls,power=False):
    tree=tuple(json.loads((Path(__file__).resolve().parent/'targets.json').read_bytes())[str(ix)])
    keys=[(-1,-1),*((k,-1)for k in range(N)),*((k,h)for h in ls for k in range(N)if k!=h)]
    if power:keys.extend((k,h+N) for h in ls for k in range(N) if k!=h)
    def ht(k,h):return {keys.index((k,h)):1}if (k,h)in keys else {}
    x=ht(-1,-1);eq=[];rs=[];ps=[x]
    for k in range(N):
        H=ht(k,-1);ps.extend((H,add((3,x),(-4,H))))
        for i in ls:
            S=ht(k,i)
            if not S:continue
            ps.extend((S,add((10,x),(-9,S)),add((4,H),(-1,S)),add((48,x),(-25,H),(-25,S))))
    paths=[[0]]
    for i,p in enumerate(tree,1):paths.append(paths[p]+[i])
    for i,p in enumerate(tree,1):
        cand=[k for k,path in enumerate(paths) if i not in path and len(path)>=len(paths[i])-1]
        if len(cand)==1:
            assert cand==[p]
            for k,h in [(i,p),(p,i)]:
                if h in ls:ps.append(add((8,ht(k,-1)),(-3,ht(k,h))))
    for i in (-1,*ls):
        total=add((-3,x),*[(1,ht(k,i)) for k in range(N)])
        eq.extend(product(total,{t:1})for t in range(D))
        for a in range(N):
            eq.append(add(*[(1,product(ht(k,i),mono(a,k)))for k in range(N)],(1,mono(i,a) if i>=0 else {})))
    if power:
        for i in ls:
            tot=add(*[(1,ht(k,N+i)) for k in range(N)])
            ps.extend((add((6,x),(-1,tot)),add((3,tot),(-10,x))))
            for a in range(N):
                eq.append(add((2,mono(a,i)),*[(1,product(ht(k,N+i),mono(a,k))) for k in range(N)]))
            for k in range(N):
                if k==i:continue
                H=ht(k,-1);S=ht(k,i);T=ht(k,N+i)
                ps.extend((T,add((4,S),(-1,T))))
                for t in (1,2,3):
                    ps.append(add((1,T),(-2*t,S),(t*t,H)))
    assert len(o)==1 and not power
    root=Path(__file__).resolve().parent
    fs=forms(tree,o[0])+cuts(tree,o[0],get(root/'ranges'/f'{ix}-{o[0]}.gz'))
    gs=[{t:v*(1+(a!=b))for t,(v,(a,b)) in enumerate(zip(f,pairs)) if v}for f in fs]
    for h in ps:rs.extend(product(h,g) for g in gs)
    rays=[(1,0,0)]+([(-1,0,o[0])] if o else [])
    rays.extend((1,i,p)for i,p in enumerate(tree,1) if all(len(path)<len(paths[i]) or i in path for path in paths))
    for sign,w,k in rays:
        H=ht(k,-1);WD=mono(w,k,sign)
        for h in ls:
            S=ht(k,h);g=mono(w,h,sign)
            rs+= [add((3,product(S,WD)),(-1,product(H,WD)),(1,product(H,g))),add((9,product(H,WD)),(-3,product(S,WD)),(-1,product(H,g)))]
    normalized=set()
    for r in rs:
        if r:
            d=math.gcd(*r.values());normalized.add(tuple(sorted((k,v//d)for k,v in r.items())))
    return keys,eq,list(map(dict,sorted(normalized))),ps
def pair_maps(keys,ls):
    for h in ls:
        for k in range(N):
            if k==h:continue
            blocks=[keys.index((k,t)) for t in (-1,h,N+h)]
            yield [D*blocks[i//N+j//N]+col(i%N,j%N) for j in range(2*N)for i in range(j+1)]
def pd_large(p,n):
    m=[[p[max(i,j)*(max(i,j)+1)//2+min(i,j)] for j in range(n)]for i in range(n)]
    prev=1
    for k in range(n):
        pivot=m[k][k]
        if pivot<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                v,r=divmod(m[i][j]*pivot-m[i][k]*m[k][j],prev)
                assert not r
                m[i][j]=m[j][i]=v
        prev=pivot
    return True
def verify(z):
    assert len(z['o'])==1 and 0<=z['o'][0]<10 and not z.get('large') and not z.get('power')
    assert z['ls'] and len(set(z['ls']))==len(z['ls']) and all(type(i)is int and 0<=i<10 for i in z['ls'])
    ks,E,R,ps=model(z['ix'],tuple(z['o']),tuple(z['ls']),z.get('power',False));r=[0]*(len(ks)*D)
    for kind,i,v in z['lin']:
        assert kind in (0,1) and type(v)==int and (kind==0 or v>=0) and i>=0
        for j,c in (E,R)[kind][i].items():r[j]+=v*c
    for i,M in z['psd']:
        assert len(M)==D and all(type(v)==int for v in M) and definite(M) and i>=0
        for k,c in ps[i].items():
            for t,(a,b) in enumerate(pairs):r[k*D+t]+=M[t]*c*(1+(a!=b))
    if z.get('large'):
        slots=list(pair_maps(ks,z['ls']))
        for b,M in z['large']:
            assert 0<=b<len(slots) and len(M)==len(slots[b]) and all(type(v)==int for v in M) and pd_large(M,2*N)
            for t,(a,c) in enumerate((a,c)for c in range(2*N)for a in range(c+1)):
                r[slots[b][t]]+=M[t]*(1+(a!=c))
    return r[0]+5*sum(map(abs,r[1:]))<0 if z.get("power",False) else 9*r[0]+10*sum(map(abs,r[1:]))<0
def solve(ix,o,ls,power=False,cone=False):
    import numpy as np,clarabel
    from scipy.sparse import coo_matrix,csc_matrix
    keys,E,R,ps=model(ix,o,ls,power);n=D*len(keys);rr=[];cc=[];vv=[];b=[]
    def row(f,rhs):
        i=len(b);b.append(rhs)
        for j,v in f.items():rr.append(i);cc.append(j);vv.append(v)
    def linear(fs,sign,slack):
        for f in fs:
            norm=max(map(abs,f.values()));z={k:sign*v/norm for k,v in f.items()}
            if slack:z[n]=-1
            row(z,0)
    linear(E,1,False);row({0:1},1);linear(R,-1,True)
    C=[clarabel.ZeroConeT(len(E)+1),clarabel.NonnegativeConeT(len(R))]
    for h in ps:
        norm=max(map(abs,h.values()))
        for t,(a,c) in enumerate(pairs):
            f={k*D+t:-v*(1 if a==c else 2**.5)/norm for k,v in h.items()}
            if a==c:f[n]=-1
            row(f,0)
        C.append(clarabel.PSDTriangleConeT(N))
    slots=list(pair_maps(keys,ls)) if cone else []
    large_pairs=[(a,c) for c in range(2*N) for a in range(c+1)]
    for maps in slots:
        for j,(a,c) in zip(maps,large_pairs):
            f={j:-1 if a==c else -2**.5}
            if a==c:f[n]=-1
            row(f,0)
        C.append(clarabel.PSDTriangleConeT(2*N))
    A=coo_matrix((vv,(rr,cc)),shape=(len(b),n+1)).tocsc()
    s=clarabel.DefaultSettings();s.max_threads=1;s.verbose=False
    z=clarabel.DefaultSolver(csc_matrix((n+1,n+1)),np.r_[np.zeros(n),1],A,np.array(b,dtype=float),C,s).solve()
    print(ix,o,ls,z.status,z.x[-1],z.solve_time,flush=True)
    if z.x[-1]<1e-8:return
    for den in (10**8,10**10,10**12,10**14):
        out=dict(ix=ix,o=o,ls=ls,power=power,lin=[],psd=[])
        for kind,fs,sign,off in [(0,E,-1,0),(1,R,1,len(E)+1)]:
            for i,f in enumerate(fs):
                v=round(sign*den*z.z[off+i]/max(map(abs,f.values())))
                if kind:v=max(0,v)
                if v:out['lin'].append([kind,i,v])
        off=len(E)+1+len(R)
        for i,h in enumerate(ps):
            norm=max(map(abs,h.values()));M=np.zeros((N,N))
            for t,(a,c) in enumerate(pairs):M[a,c]=M[c,a]=z.z[off+t]/(norm*(1 if a==c else 2**.5))
            off+=D
            if np.max(np.abs(M))*den<1:continue
            shift=math.ceil(max(0,-den*np.linalg.eigvalsh(M)[0]))+6
            out['psd'].append([i,[round(den*M[a,c])+(shift if a==c else 0)for a,c in pairs]])
        if slots:
            out['large']=[]
            for b,maps in enumerate(slots):
                M=np.zeros((2*N,2*N))
                for t,(a,c) in enumerate(large_pairs):M[a,c]=M[c,a]=z.z[off+t]/(1 if a==c else 2**.5)
                off+=len(maps)
                if np.max(np.abs(M))*den<1:continue
                shift=math.ceil(max(0,-den*np.linalg.eigvalsh(M)[0]))+N+2
                out['large'].append([b,[round(den*M[a,c])+(shift if a==c else 0)for a,c in large_pairs]])
        if verify(out):
            p=Path('foot-block-data') / (('cone' if cone else 'power' if power else 'moment')+f'-{ix}-'+''.join(map(str,o))+'-'+''.join(map(str,ls))+'.gz')
            p.parent.mkdir(exist_ok=True)
            p.write_bytes(gzip.compress(json.dumps(out,separators=(',',':')).encode(),mtime=0))
            print('exact',p,flush=True);return
if __name__=='__main__':
    if sys.argv[1]=='check':
        for p in sys.argv[2:]:assert verify(json.loads(gzip.decompress(Path(p).read_bytes())));print(p,'verified')
    else:solve(int(sys.argv[1]),tuple(map(int,sys.argv[2])),tuple(map(int,sys.argv[3])),sys.argv[4:] in (['power'],['cone']),sys.argv[4:]==['cone'])
