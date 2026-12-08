"""Compact shared mass and opposite-source Gram blocks with both supported rays."""
from foot import *
from cov import raw,search,certify
from verify import marked,covered
from primitives import sym,unit
def model(p,j,ls,order,cell):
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
    P=B.paths(p)
    relations={(a,a)for a in range(10)}|{(parent,i)for i,parent in enumerate(p,1)}
    relations.add((1,2)) # the two unmarked root leaves are exchangeable in these eight cells
    relations.add((1,3)if cell[0]==0 else (3,1))
    relations.add((7,8)if cell[1]==0 else (8,7))
    for mid in range(10):
        for a in range(10):
            if (a,mid)in relations:relations.update((a,b)for b in range(10)if (mid,b)in relations)
    for a,b in sorted(relations):
        if a!=b:base.append(combine((1,sym(unit[a],unit[a])),(-1,sym(unit[b],unit[b]))))
    rays=[(0,0,1),(0,j,-1)];adj=set()
    for a,parent in enumerate(p,1):
        if all(len(P[k])<len(P[a]) or (a,k)in relations for k in range(10)):rays.append((a,parent,1))
        if all(k in (a,parent) or len(P[k])<len(P[a])-1 or (a,k)in relations for k in range(10)):
            adj.update(((a,parent),(parent,a)))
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
    for a,k,sg in rays:
        for h in ls:
            d=col(a,k);mu=maps[h,k][d]if h!=k else {};H=maps[-1,k]
            for aa,bb,cc in [(3,-1,1),(-3,9,-1)]:
                q=raw((aa*sg,mu),(bb*sg,H[d]),(cc*sg,H[col(a,h)]))
                if q:R.append(q)
    for h,k in sorted(adj):
        if h not in ls:continue
        A=comb(maps[-1,k],maps[h,k],8,-3)
        cones.append((10,A))
        for f in fs:R.append(raw(*[(v,A[t])for t,v in f.items()]))
    zero=[{}]*D
    for h in ls:
        R.append(raw(*[(c,M[col(k,k)])for k in range(10)for c,M in [(3,maps.get((h,k),zero)),(-1,maps[-1,k])]]))
        for d in range(1,len(order)+1):
            subset=order[:d]
            flux=raw(*[(c,A)for k in subset for c,A in [(1,maps[-1,k][col(0,k)]),(-3,maps.get((h,k),zero)[col(0,k)]),(-1,maps[-1,k][col(0,h)])]])
            R.append(flux);R.append(raw((-1,flux),*[(-8,maps[-1,k][col(0,k)])for k in subset]))
    return D*o,E,R,groups,cones
