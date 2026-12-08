from rules import *
@cache
def envelope2(d,m):
    sectors=[]
    for l in range(min(180,90*d)):
        r=l+1
        c,C=cosine(F(r))[0],cosine(F(l))[1]
        U=max(F(0),cosine(F(l,d))[1])**d;L=F(0)
        if m:
            v=cosine(F(180-r,m))[1]
            if v<=0:continue
            L=1/(2*v**m)
            if L>U:continue
        sectors.append((L,U,c,C))
    assert sectors
    # Coefficients are pairs for scalar x*norm² + y*axial.
    bounds={}
    for a,b in [(0,1)]+[(1,s)for s in (-4,-2,-1,F(-1,2),0,F(1,2),1,2,4)]:
        lo=F(10);hi=-lo
        for L,U,c,C in sectors:
            s=min(b*c,b*C);t=max(b*c,b*C)
            if a==1:
                u=min(U,max(L,-s/2))
                low=u*u+s*u;high=max(U*U+t*U,L*L+t*L)
            else:low=min(s*L,s*U);high=max(t*L,t*U)
            lo=min(lo,low);hi=max(hi,high)
        bounds[a,b]=(F(floor(lo*1000),1000),F(ceil(hi*1000),1000))
    return bounds

@cache
def ranges2(p,j):
    ps=paths(p);E=len(ps[j]);root=sym(unit[0],unit[0]);ax=[sym(unit[0],e) for e in unit]
    rr=[];bounds=[(F(1),F(1))]
    for i in range(1,10):
        d=len(ps[i])-1;m=E-d if i in ps[j] else 0
        env=envelope2(d,m);v=sym(unit[i],unit[i])
        for (a,b),(lo,hi) in env.items():rr.extend((combine((a,v),(b,ax[i]),(-lo,root)),combine((-a,v),(-b,ax[i]),(hi,root))))
        bounds.append(env[0,1])
    lo,hi=bounds[j];bounds[j]=(lo,min(hi,F(-1,2)))
    return rr,[(max(a,lo),b) for a,b in bounds]

def planar_rows(p,u,v,j):
    rr,bounds=ranges2(p,j);rr=list(rr)
    root=sym(unit[0],unit[0]);ax=[sym(unit[0],e) for e in unit]
    lat=[i for i in range(10) if i not in (u,v)]
    thresholds=sorted({F(n,30)for n in range(-20,4)}|{x for a in bounds for x in a})
    for c in thresholds:
        for h in lat:
            terms=[(-9,ax[h]),(-18*c,root)]
            for i in lat:
                a,b=bounds[i]
                if i==h or c<=a:continue
                if c>=b:terms.extend(((10*c,root),(-10,ax[i])))
                else:
                    slope=10*(c-a)/(b-a)
                    terms.extend(((slope*b,root),(-slope,ax[i])))
            rr.append(combine(*terms))
    return list(dict.fromkeys(rr))
