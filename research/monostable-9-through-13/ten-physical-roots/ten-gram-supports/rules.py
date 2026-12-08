"""Necessary Gram rows for a root minimizer, including capped projection chords."""
from fractions import Fraction as F
from functools import cache,reduce
from math import floor,ceil,gcd,lcm
from angle_bound import cosine
from primitives import N,D,forms,unit,sym
from geometry import geometry

def normalized(values):
    den=lcm(*(F(v).denominator for v in values))
    vals=[int(v*den) for v in values]
    g=reduce(gcd,vals,0) or 1
    return tuple(v//g for v in vals)

def combine(*terms):
    den=lcm(*(F(q).denominator for q,v in terms))
    out=[0]*D
    for q,row in terms:
        n=int(q*den)
        for t,x in enumerate(row):
            if x:out[t]+=n*x
    g=reduce(gcd,out,0) or 1
    return tuple(x//g for x in out)

def paths(tree):
    out=[(0,)]
    for i,p in enumerate(tree,1):out.append((*out[p],i))
    return out

@cache
def envelope(d,m):
    sectors=[]
    for l in range(min(180,90*d)):
        r=l+1
        c,C=cosine(F(r))[0],cosine(F(l))[1]
        U=max(F(0),cosine(F(l,d))[1])**d;L=F(0)
        if m:
            v=cosine(F(180-r,m))[1]
            if v<=0:continue
            L=1/(3*v**m)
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
def base(tree):return forms(tree,-1)+geometry(tree)

@cache
def shape_rows(tree,j):
    p=paths(tree);end=len(p[j]);root=sym(unit[0],unit[0]);ax=[sym(unit[0],e)for e in unit]
    fs=list(base(tree))
    fs.append(combine((-1,root),(-3,ax[j])))
    fs.extend(combine((1,ax[k]),(-1,ax[j]))for k in range(N)if k!=j)
    bounds=[(F(1),F(1))]
    for i in range(1,N):
        d=len(p[i])-1;m=end-d if i in p[j] else 0
        env=envelope(d,m);v=sym(unit[i],unit[i])
        for (a,b),(low,high)in env.items():
            fs.extend((combine((a,v),(b,ax[i]),(-low,root)),combine((-a,v),(-b,ax[i]),(high,root))))
        bounds.append(env[0,1])
    lo,hi=bounds[j];bounds[j]=(lo,min(hi,F(-1,3)))
    bounds=[(max(a,lo),b)for a,b in bounds]
    thresholds=sorted(set([F(n,18)for n in range(-12,2)]+[x for B in bounds for x in B if x<=0]))
    fs.extend(chords(ax,bounds,root,thresholds))
    return list(dict.fromkeys(tuple(r)for r in fs if any(r)))

def chords(f,bounds,root,thresholds):
    for c in thresholds:
        for h in range(N):
            terms=[(-9,f[h]),(-27*c,root)]
            for i,(a,b) in enumerate(bounds):
                if i==h or c<=a:continue
                if c>=b:terms.extend(((10*c,root),(-10,f[i])))
                else:
                    s=10*(c-a)/(b-a)
                    terms.extend(((s*b,root),(-s,f[i])))
            yield combine(*terms)
