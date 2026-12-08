"""Compact shared mass and opposite-source Gram blocks with both supported rays."""
from foot import *
from cov import raw,search,certify
from verify import marked,covered
from primitives import sym,unit
def model(p,j,ls):
    from rules import paths
    base=B.shape_rows(p,j)
    # The analytic shape rows have large tilt families. Retain tree, predecessor,
    # and ancestor constraints; keep root-minimum ordering explicitly.
    from primitives import forms
    base=forms(p,j)
    fs=[{t:z*(1+(a!=b))for t,(z,(a,b))in enumerate(zip(f,pairs))if z}for f in base]
    E=[];R=[];cones=[];o=1;maps={}
    XX=[coord(t)for t in range(D)]
    def comb(u,v,c,d):return [raw((c,x),(d,y))for x,y in zip(u,v)]
    groups=[]
    for h in [-1,*ls]:
        units=[]
        for k in range(10):
            if k==h:continue
            g=[coord(D*o+t)for t in range(D)];o+=1;maps[h,k]=g;units.append(g)
            if h==-1:z=[g,comb(XX,g,1,-4)]
            else:z=[g,comb(XX,g,10,-27),comb(maps[-1,k],g,4,-1)]
            for A in z:
                cones.append((10,A))
                for q in fs:R.append(raw(*[(v,A[t])for t,v in q.items()]))
            if h>=0:
                R.append(raw((16,XX[0]),(-25,maps[-1,k][0]),(-25,g[0])))
        for t in range(D):E.append(raw((-1,XX[t]),*[(1,g[t])for g in units]))
        for a in range(10):
            target=[] if h<0 else [(1,XX[col(a,h)])]
            E.append(raw(*target,*[(1 if h<0 else 3,maps[h,k][col(a,k)])for k in range(10)if k!=h]))
    R.extend(fs);P=paths(p)
    for a,k,sg in [(0,0,1),(0,j,-1),*[(i,p[i-1],1)for i in range(1,10)if all(len(q)<len(P[i])or i in q for q in P)]]:
        for h in ls:
            d=col(a,k);mu=maps[h,k][d]if h!=k else {};H=maps[-1,k]
            for aa,bb,cc in [(3,-1,1),(-3,9,-1)]:
                q=raw((aa*sg,mu),(bb*sg,H[d]),(cc*sg,H[col(a,h)]))
                if q:R.append(q)
    return D*o,E,R,groups,cones
def run(ids,ls,check):
    for t in ids:
        p=trees[t];assert p in allowed
        f=Path(__file__).with_name(f'focus-{t}-'+''.join(map(str,ls))+'.gz')
        data=get(f)if f.exists()else{};seen=set()
        for j,path in enumerate(B.paths(p)):
            s=marked(p,j)
            if len(path)<=4 or s in seen:continue
            seen.add(s)
            if check and str(j)not in data:continue
            m=model(p,j,ls)
            if str(j)in data:assert certify(m,data[str(j)]);continue
            print(t,j,end=' ',flush=True);z=search(m);print('EXACT' if z else 'open',flush=True)
            if z:data[str(j)]=z;f.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
        print(t,'closed',sorted(data),'FULL' if covered(p,map(int,data))else '',flush=True)
if __name__=='__main__':run(list(map(int,sys.argv[3:])),list(map(int,sys.argv[2])),sys.argv[1]=='check')
