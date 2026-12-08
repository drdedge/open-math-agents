"""Compact shared mass and opposite-source Gram blocks with both supported rays."""
from foot import *
from cov import raw,search,certify
from verify import marked,covered
from primitives import sym,unit
def model(p,j,ls,order):
    from rules import paths
    base=B.shape_rows(p,j)
    # The analytic shape rows have large tilt families. Retain tree, predecessor,
    # and ancestor constraints; keep root-minimum ordering explicitly.
    from primitives import forms
    base=forms(p,j)
    from rules import combine
    fsroot=[sym(unit[0],unit[k])for k in range(10)]
    for d,k in enumerate(order):
        base.extend(combine((1,fsroot[q]),(-1,fsroot[k]))for q in range(10)if q not in order[:d+1])
    for h in range(10):
        rem=([k for k in order if k!=h]+[order[-1]]*3)[:3]
        base.append(combine((-9,fsroot[h]),*[(m,fsroot[k]) for m,k in zip((-10,-10,-7),rem)]))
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
    zero=[{}]*D
    for h in ls:
        R.append(raw(*[(c,M[col(k,k)])for k in range(10)for c,M in [(3,maps.get((h,k),zero)),(-1,maps[-1,k])]]))
        for d in range(1,len(order)+1):
            subset=order[:d]
            flux=raw(*[(c,A)for k in subset for c,A in [(1,maps[-1,k][col(0,k)]),(-3,maps.get((h,k),zero)[col(0,k)]),(-1,maps[-1,k][col(0,h)])]])
            R.append(flux);R.append(raw((-1,flux),*[(-8,maps[-1,k][col(0,k)])for k in subset]))
    return D*o,E,R,groups,cones
def run(mode,t,labels,d):
    from itertools import permutations
    goal=get(root/'ten-ranked'/f'georank-{t}-1000000000.gz')
    for f in (root/'ten-ranked').glob(f'lift-{t}-*.gz'):goal.update(get(f))
    if t==112:goal.update({'6':1,'9':1})
    p=trees[t];ls=list(map(int,labels))
    def cover(k):return any(k[:i]in goal for i in range(1,len(k)+1))
    live=[o for o in permutations(range(10),4)if not cover(''.join(map(str,o)))]
    prefix=f'prefix-edge-{t}-{labels}-'
    for o in sorted({x[:d]for x in live}):
        key=''.join(map(str,o));f=Path(__file__).with_name(prefix+key+'.gz')
        if mode=='check' and not f.exists():continue
        if mode!='check' and any(list(Path(__file__).parent.glob(f'prefix-edge-{t}-*-{key[:i]}.gz'))for i in range(1,d+1)):continue
        m=model(p,o[0],ls,o)
        if f.exists():assert certify(m,get(f));print(t,key,'verified',flush=True);continue
        print(t,key,end=' ',flush=True);z=search(m);print('EXACT'if z else 'open',flush=True)
        if z:f.write_bytes(gzip.compress(json.dumps(z,separators=(',',':')).encode(),mtime=0))
if __name__=='__main__':run(sys.argv[1],int(sys.argv[2]),sys.argv[3],int(sys.argv[4]))
