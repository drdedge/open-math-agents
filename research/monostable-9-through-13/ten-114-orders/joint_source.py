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
    power={}
    # Four times U_k is the integral of squared slack on facet k.
    for h in ls:
        cells={}
        for k in range(10):
            if k==h:continue
            U=[coord(D*o+t)for t in range(D)];o+=1;cells[k]=U;power[h,k]=U
            H=maps[-1,k];S=maps[h,k]
            for fac in (U,comb(S,U,1,-1)):
                cones.append((10,fac))
                for f in fs:R.append(raw(*[(v,fac[t])for t,v in f.items()]))
            packed=[]
            for b in range(20):
                for a in range(b+1):
                    if b<10:packed.append(H[col(a,b)])
                    elif a<10:packed.append(S[col(a,b-10)])
                    else:packed.append(raw((4,U[col(a-10,b-10)])))
            cones.append((20,packed))
        M=[raw(*[(1,A[t])for A in cells.values()])for t in range(D)]
        for fac in (comb(M,XX,18,-5),comb(XX,M,1,-2)):
            cones.append((10,fac))
            for f in fs:R.append(raw(*[(v,fac[t])for t,v in f.items()]))
        for k,U in cells.items():
            H=maps[-1,k];S=maps[h,k]
            for a,b in ((0,1),(4,-1)):
                first=comb(H,S,a,b)
                second=[raw((a*a,H[t]),(2*a*b,S[t]),(4*b*b,U[t]))for t in range(D)]
                total=[raw(((a+b)**2-b*b,XX[t]),(4*b*b,M[t]))for t in range(D)]
                upper=[raw((31,total[t]),(F(62,3)*(a+b)**2,XX[t]),(-100,second[t]))for t in range(D)]
                for f in fs:R.append(raw(*[(v,upper[t])for t,v in f.items()]))
                for a0,l,sg in [(0,0,1),(0,j,-1),*[(v,p[v-1],1)for v in range(1,10)if all(len(q)<len(P[v])or v in q for q in P)]]:
                    if l!=k:continue
                    d=col(a0,k);e=col(a0,h)
                    def pt(A):return raw(((a+b)*sg,A[d]),(-b*sg,A[e]))
                    R.extend((raw((6*sg,first[d]),(1,pt(first)),(-2,pt(H)),(-2*sg,second[d])),
                              raw((2*sg,second[d]),(-1,pt(first)))))
                    for u in (0,1,2,3,4):
                        for v in (0,1,2,3,4):
                            R.append(raw((8*sg,second[d]),(2,pt(first)),(-2*u,pt(H)),(-18*v*sg,first[d]),((u*u+9*v*v)*sg,H[d])))
        for a0 in range(10):
            E.append(raw((1,XX[col(a0,h)]),*[(6,A[col(a0,k)])for k,A in cells.items()]))
    from itertools import combinations
    cross={}
    for h,l in combinations(ls,2):
        mixed={}
        for k in range(10):
            H=maps[-1,k];S=maps.get((h,k),zero);T=maps.get((l,k),zero)
            U=power.get((h,k),zero);V=power.get((l,k),zero)
            if k in (h,l):M=zero
            else:
                M=[coord(D*o+t)for t in range(D)];o+=1
                packed=[]
                for b in range(30):
                    for a in range(b+1):
                        block=((H,S,T),(S,U,M),(T,M,V))[a//10][b//10]
                        mult=4 if min(a,b)>=10 else 1
                        packed.append(raw((mult,block[col(a%10,b%10)])))
                cones.append((30,packed))
            mixed[k]=M
            cross[h,l,k]=M
            for aa,bb in [(0,1),(4,-1)]:
                for cc,dd in [(0,1),(4,-1)]:
                    integral=[raw((aa*cc,H[t]),(bb*cc,S[t]),(aa*dd,T[t]),(4*bb*dd,M[t]))for t in range(D)]
                    cones.append((10,integral))
                    for f in fs:R.append(raw(*[(v,integral[t])for t,v in f.items()]))
                    for a0,kk,sg in [(0,0,1),(0,j,-1),*[(v,p[v-1],1)for v in range(1,10)if all(len(q)<len(P[v])or v in q for q in P)]]:
                        if kk!=k:continue
                        d=col(a0,k);e=col(a0,h);el=col(a0,l)
                        # Planar divergence on F_k of (x-y) f(x)g(x).
                        R.append(raw((4*sg,integral[d]),(-sg*(aa+bb)*cc,H[d]),(-sg*(aa+bb)*dd,T[d]),(bb*sg*cc,H[e]),(bb*sg*dd,T[e]),(-sg*(cc+dd)*aa,H[d]),(-sg*(cc+dd)*bb,S[d]),(dd*sg*aa,H[el]),(dd*sg*bb,S[el])))
        for a in range(10):
            E.append(raw((1,XX[col(a,h)]),(1,XX[col(a,l)]),*[(12,A[col(a,k)])for k,A in mixed.items()]))
        for aa,bb in ((0,1),(4,-1)):
            for cc,dd in ((0,1),(4,-1)):
                facs=[]
                for k in range(10):
                    H=maps[-1,k];S=maps.get((h,k),zero);T=maps.get((l,k),zero);M=mixed[k]
                    facs.append([raw((aa*cc,H[t]),(bb*cc,S[t]),(aa*dd,T[t]),(4*bb*dd,M[t]))for t in range(D)])
                total=[raw(*[(1,w[t])for w in facs])for t in range(D)]
                cap=[raw((F(31,100),total[t]),(F(31,150)*(aa+bb)*(cc+dd),XX[t]))for t in range(D)]
                for w in facs:
                    diff=comb(cap,w,1,-1)
                    cones.append((10,diff))
                    for f in fs:R.append(raw(*[(v,diff[t])for t,v in f.items()]))
                ranks=[k for k in order if not (k==h and aa==0)and not(k==l and cc==0)]
                if len(ranks)>=3:
                    A,B0,C=[col(0,k)for k in ranks[:3]]
                    R.append(raw((-bb*(cc+dd),XX[col(0,h)]),(-dd*(aa+bb),XX[col(0,l)]),(-3,cap[A]),(-3,cap[B0]),(6,cap[C]),(-3,total[C])))
    # A convex integral of [1,s_1,s_2,s_3][1,s_1,s_2,s_3]^T,
    # times the common Gram matrix or any nonnegative Gram row.
    cones=[(d,A) for d,A in cones if d<=10]
    coords=sorted(set([0,*ls,*order[:2]]))
    for k in range(10):
        src=[None]+[h for h in ls if h!=k]
        def term(a,b,d):
            if b==0:return maps[-1,k][d]
            h,l=src[a],src[b]
            if a==0:return maps[l,k][d]
            A=power[h,k] if h==l else cross[h,l,k]
            return raw((4,A[d]))
        idx=[(v,g) for v in range(len(src)) for g in coords]
        cones.append((len(idx),[term(a,b,col(c,d)) for u,(b,d) in enumerate(idx) for a,c in idx[:u+1]]))
        # Scalar shadow/predecessor comparisons and active root order gaps
        # are nonnegative in every physical configuration.
        for f in fs:
            if len(f)>4:continue
            cones.append((len(src),[raw(*[(v,term(a,b,t))for t,v in f.items()])for b in range(len(src))for a in range(b+1)]))
    return D*o,E,R,groups,cones
