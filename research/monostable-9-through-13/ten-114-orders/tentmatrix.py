"""Compact shared mass and opposite-source Gram blocks with both supported rays."""
from foot import *
from cov import raw,search,certify
from verify import marked,covered
from primitives import sym,unit
def model(p,j,ls,order,quad):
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
    ls=quad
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
        if h==0:
            from math import ceil
            sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'nine-weighted'))
            from shape205 import cosine
            length=len(P[j])
            endpoint=F(ceil(10000*cosine(F(180,length))[1]**length),10000)
            assert 0<endpoint<=1
            ratio=1+(3/endpoint**2-2/endpoint+3)/24
            residual=comb(M,XX,4,-ratio)
            # Tangents to d^-2 and d^-1, retaining the exact shared
            # scalar Gram product via M_{0j} in the second family.
            for t in (F(1,3),F(7,20),F(3,8),F(2,5),F(5,12),F(9,20),endpoint):
                R.append(raw((36*t**3,M[0]),(-9*t**3-3*t,XX[0]),(-2,XX[col(0,j)])))
                R.append(raw((-36*t*t,M[col(0,j)]),(9*t*t-1,XX[col(0,j)]),(-2*t,XX[0])))
                # Convex supporting lines for d -> 3/d^2-2/d+3,
                # and d -> 3/d-2+3d for the Gram entry M_0j.
                R.append(raw((96*t**3,M[0]),(-27*t**3+4*t*t-9*t,XX[0]),(2*t-6,XX[col(0,j)])))
                R.append(raw((-96*t*t,M[col(0,j)]),(27*t*t-3,XX[col(0,j)]),(2*t*t-6*t,XX[0])))
            cones.append((10,residual))
            for f in fs:R.append(raw(*[(v,residual[t]) for t,v in f.items()]))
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
        # Signed mixed source covariance at every geometrically attained ray.
        dims=[h,l]
        moments={(h,h):[power.get((h,k),zero)for k in range(10)],
                 (l,l):[power.get((l,k),zero)for k in range(10)],
                 (h,l):[mixed[k]for k in range(10)]}
        if 0 in ls:
            # Both opposite axial ray points lie in P. Thus every projection
            # is bounded in variance by the two-endpoint tent inequality.
            # Multiplying by X00 or by -X0j yields two Schur complements.
            for d0,sg0,factor in [(col(0,0),1,(3/endpoint**2-2/endpoint+3)/40),
                                   (col(0,j),-1,F(1,15))]:
                def opp(a,b):
                    if b<2:
                        C=moments[dims[a],dims[b]]
                        return raw(*[(F(12,5)*sg0,M[d0])for M in C],(-F(3,5)*sg0,XX[d0]))
                    if a<2:return XX[col(0,dims[a])]
                    return raw((sg0/factor,XX[d0]))
                cones.append((3,[opp(a,b) for b in range(3) for a in range(b+1)]))
        for a0,k,sg in [(0,0,1),(0,j,-1),*[(v,p[v-1],1)for v in range(1,10)if all(len(q)<len(P[v])or v in q for q in P)]]:
            d=col(a0,k);H=maps[-1,k]
            def apex(a,b):
                if b<2:
                    i=dims[a];g=dims[b];U=moments[i,g]
                    return raw((-9*sg,XX[d]),*[(36*sg,M[d])for M in U])
                if a<2:return raw((sg,XX[col(a0,dims[a])]))
                return raw((sg,XX[d]))
            cones.append((3,[apex(a,b)for b in range(3)for a in range(b+1)]))
            def face(a,b):
                if b<2:
                    i=dims[a];g=dims[b];U=moments[i,g][k]
                    S=maps.get((i,k),zero);T=maps.get((g,k),zero)
                    return raw((32*sg,U[d]),(sg,S[d]),(-sg,S[col(a0,g)]),(sg,T[d]),(-sg,T[col(a0,i)]))
                if a<2:
                    i=dims[a]
                    if b==2:return raw((sg,H[d]),(-sg,H[col(a0,i)]))
                    return raw((9*sg,maps.get((i,k),zero)[d]))
                if a==b:return raw(((1 if a==2 else 9)*sg,H[d]))
                return {}
            cones.append((4,[face(a,b)for b in range(4)for a in range(b+1)]))
        # Local planar integration by parts for a product of nonnegative
        # affine slacks, using edge averages of that product.
        subsets={(0,1,tuple(order[:d])) for d in range(1,len(order)+1)}
        for a0,k,sg in [(0,0,1),(0,j,-1),*[(v,p[v-1],1)for v in range(1,10)if all(len(q)<len(P[v])or v in q for q in P)]]:
            subsets.add((a0,-sg,(k,)))
        for i,g in ((h,h),(h,l),(l,l)):
            for u,b in ((0,1),(4,-1)):
                for v,dg in ((0,1),(4,-1)):
                    alpha=u+b;beta=v+dg
                    sA=[];sB=[];T=[]
                    for k in range(10):
                        H=maps[-1,k];S=maps.get((i,k),zero);Q=maps.get((g,k),zero);U=moments[i,g][k]
                        sA.append(comb(H,S,u,b));sB.append(comb(H,Q,v,dg))
                        T.append([raw((u*v,H[t]),(b*v,S[t]),(u*dg,Q[t]),(4*b*dg,U[t]))for t in range(D)])
                    trace=raw((F(-2*b*dg,3),XX[col(i,g)]),*[(c,w[k][col(k,k)])for k in range(10)for c,w in ((4,T),(-alpha,sB),(-beta,sA))])
                    R.append(trace)
                    for a0,sg,lower in sorted(subsets):
                        flux=raw(*[(sg*c,row)for k in lower for c,row in ((alpha,sB[k][col(a0,k)]),(beta,sA[k][col(a0,k)]),(-4,T[k][col(a0,k)]),(-b,sB[k][col(a0,i)]),(-dg,sA[k][col(a0,g)]))])
                        R.append(flux)
                        for single,sl,coeff,mean in ((sA,i,b,alpha),(sB,g,dg,beta)):
                            up=raw(*[(sg*c,row)for k in lower for c,row in ((mean,maps[-1,k][col(a0,k)]),(-3,single[k][col(a0,k)]),(-coeff,maps[-1,k][col(a0,sl)]))])
                            R.append(raw((4,up),(-1,flux)))
        # In the affine-function basis the flow itself is an edge integral
        # of vv^T. This includes signed affine squares, not just slack pairs.
        sides={None:[maps[-1,k]for k in range(10)],h:[maps.get((h,k),zero)for k in range(10)],l:[maps.get((l,k),zero)for k in range(10)]}
        src=[None,h,l];tr=[];fl={s:[]for s in sorted(subsets)}
        for jb,g in enumerate(src):
            for i in src[:jb+1]:
                A=sides[i];Sg=sides[g]
                U=Sg if i is None else [comb(M,zero,4,0)for M in moments[i,g]]
                corrections=[]if i is None or g is None else [(F(-2,3),XX[col(i,g)])]
                tr.append(raw(*corrections,*[(c,w[k][col(k,k)])for k in range(10)for c,w in ((4,U),(-1,A),(-1,Sg))]))
                for key in fl:
                    a0,sg,lower=key
                    terms=[(sg*c,w[k][col(a0,k)])for k in lower for c,w in ((1,A),(1,Sg),(-4,U))]
                    if i is not None:terms.extend((-sg,Sg[k][col(a0,i)])for k in lower)
                    if g is not None:terms.extend((-sg,A[k][col(a0,g)])for k in lower)
                    fl[key].append(raw(*terms))
        cones.append((3,tr));cones.extend((3,block)for block in fl.values())
    return D*o,E,R,groups,cones
