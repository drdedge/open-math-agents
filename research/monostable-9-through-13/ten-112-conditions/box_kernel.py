"""Compact shared mass and opposite-source Gram blocks with both supported rays."""
from foot import *
from cov import raw,search,certify
from verify import marked,covered
from primitives import sym,unit
def model(p,j,ls,order,pivot,box):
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
    # One of four normals is a linear combination of the other three
    # with coefficients in [-1,1]. Coefficient moments share both the Gram
    # matrix and every physical facet mass.
    n=D*o;v=pivot;V={};bs=range(4)
    def C(g,h):return V[min(g,h),max(g,h)]
    for b in bs:
        for a in range(b+1):
            if a==b==v:V[a,b]=XX;continue
            V[a,b]=[coord(n+t)for t in range(D)];n+=D
    def packM(d,fn):return d,[fn(a,b)for b in range(d)for a in range(b+1)]
    ind=[a for a in range(40)if a!=10*v+ls[v]]
    cones.append(packM(39,lambda a,b:C(ind[a]//10,ind[b]//10)[col(ind[a]%10,ind[b]%10)]))
    for g in bs:
        if g!=v:
            cones.append((10,comb(XX,C(g,g),1,-1)))
            for sign in (-1,1):cones.append((10,comb(XX,C(g,v),1,sign)))
    def polynomial(a,b,x,y,sg):
        return [raw((sg,C(a,b)[t]),(-sg*x,C(b,v)[t]),(-sg*y,C(a,v)[t]),(sg*x*y,XX[t]))for t in range(D)]
    factors=[]
    for b in bs:
        if b==v:continue
        for a in range(b+1):
            if a==v:continue
            l,u=box[a];m0,m1=box[b]
            for x,y,sg in set(((l,m0,1),(u,m1,1),(l,m1,-1),(u,m0,-1))):
                proj=polynomial(a,b,x,y,sg);cones.append((10,proj))
                for f in fs:R.append(raw(*[(w,proj[t])for t,w in f.items()]))
                factors.append((a,b,x,y,sg))
    for f in fs:
        cones.append(packM(4,lambda a,b:raw(*[(z,C(a,b)[t])for t,z in f.items()])))
    for a in bs:
        for k in range(10):
            E.append(raw(*[(1,C(a,b)[col(k,ls[b])])for b in bs]))
    # Equality between affine slacks at the same facet centroid.
    S={};base={(a,b):C(a,b)[0]for b in bs for a in range(b+1)}
    for h in [-1,*ls]:
        for k in range(10):
            W=maps.get((h,k),zero);m={}
            for b in bs:
                for a in range(b+1):
                    if h==k:z={}
                    elif a==b==v:z=W[0]
                    else:z=coord(n);n+=1
                    m[a,b]=z
            S[h,k]=m
            if h==k:continue
            cap=F(1,4)if h<0 else F(10,27)
            cones.append(packM(4,lambda a,b:m[a,b]))
            cones.append(packM(4,lambda a,b:raw((cap,base[a,b]),(-1,m[a,b]))))
            if h>=0:cones.append(packM(4,lambda a,b:raw((4,S[-1,k][a,b]),(-1,m[a,b]))))
            for a,b,x,y,sg in factors:
                R.append(raw((sg,m[a,b]),(-sg*x,m[min(b,v),max(b,v)]),(-sg*y,m[min(a,v),max(a,v)]),(sg*x*y,m[v,v])))
            for a in bs:
                if a!=v:R.append(raw((1,m[v,v]),(-1,m[a,a])))
        for a,b in base:E.append(raw((-1,base[a,b]),*[(1,S[h,k][a,b])for k in range(10)]))
    for k in range(10):
        for a in bs:
            E.append(raw(*[(coef,S[h,k][min(a,b),max(a,b)])for b in bs for h,coef in ((-1,1),(ls[b],-1))]))
    return n,E,R,groups,cones
