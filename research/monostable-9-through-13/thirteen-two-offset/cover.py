from chambers import *
from fractions import Fraction as Q
from itertools import product
from math import factorial
import json,sys
from verify_near import verify
def inverse(A):
    n=len(A);m=[[Q(v) for v in r]+[Q(i==j) for j in range(n)] for i,r in enumerate(A)]
    for i in range(n):
        j=next(j for j in range(i,n) if m[j][i]);m[i],m[j]=m[j],m[i]
        z=m[i][i];m[i]=[x/z for x in m[i]]
        for j in range(n):
            if i!=j and (z:=m[j][i]):m[j]=[x-z*y for x,y in zip(m[j],m[i])]
    return [r[n:] for r in m]
G=[(i,j,4-i-j) for i in range(5) for j in range(5-i)]
A=[[x**i*y**j*z**k for i,j,k in G] for x,y,z in G]
# Positivity of homogeneous power coefficients is equivalent to Bernstein positivity.
I=inverse(A);B=[]
for r in I:
    d=lcm(*(v.denominator for v in r));B.append([(i,int(d*x)) for i,x in enumerate(r) if x])
def geom(records):
    merged={}
    for I,d,C in records:
        f=tuple(F(x,d) for r in C for x in r);merged.setdefault(f,set()).update(I)
    pts=list(merged);L=lcm(*(x.denominator for p in pts for x in p));C=[[int(x*L) for x in p] for p in pts]
    S=[merged[k] for k in pts];tris=[]
    for i in range(13):
        v=[k for k in range(len(S)) if i in S[k]]
        if len(v)<3:continue
        for a,b in combinations(v[1:],2):
            if len(S[a]&S[b])>=2:tris.append((i,v[0],a,b))
    return L,C,tris
def tri_test(K,ctx,rem,stats):
    common=lcm(*(row[2] for row in K));K=[tuple(x*(common//row[2]) for x in row) for row in K]
    n,offset,u,v,H,C,tris,nn,domain=ctx
    def evaluate(p):
        t,s,r=p
        V=[(a*t+d*s+g*r,b*t+e*s+h*r,c*t+f*s+i*r) for a,b,c,d,e,f,g,h,i in C]
        bs=[offset[i]*(t if i==u else s if i==v else r) for i in range(13)]
        mass=0;M=[0,0,0]
        for face,i,j,k in tris:
            a,b,c=V[i],V[j],V[k];z=abs(det(a,b,c))
            if bs[face]<0:z=-z
            mass+=z
            for h in range(3):M[h]+=z*(a[h]+b[h]+c[h])
        assert mass>=0
        D=[4*mass*w*H-dot(a,M) for a,w in zip(n,bs)]
        return [tuple(offset[i]*D[j]-nn[i][j]*D[i] for j in range(13) if j!=i) for i in range(13)]
    P=[tuple(x*a+y*b+z*c for a,b,c in zip(*K)) for x,y,z in G];values=[evaluate(p) for p in P]
    corner=[G.index(i) for i in [(4,0,0),(0,4,0),(0,0,4)]]
    for k,E in enumerate(values):
        if sum(min(row)>0 for row in E)<2:
            # A sample is an upper witness only if all 13 facets are genuine.
            p=P[k];den=p[2];bs=[p[0] if i==u else p[1] if i==v else den for i in range(13)]
            if min(bs)>0:
                feet=[[x*y for x in a] for a,y in zip(n,bs)]
                try:_,res=verify(feet)
                except AssertionError:pass
                else:
                    if len(res['stable'])==1:
                        open('witness.json','w').write(json.dumps([feet,res]));raise RuntimeError('EXACT MONOSTABLE')
    # A zero in any nontrivial support representation makes that facet redundant.
    # Certify the relative interior of each simplex face that can still contain 13 facets.
    subsets=[S for k in (1,2,3) for S in combinations(range(3),k)]
    needed=[]
    for S in subsets:
        w=tuple(sum(K[i][j] for i in S) for j in range(3))
        if all(dot(r,w)>0 for r in domain):
            ids=[t for t,g in enumerate(G) if all(i in S or g[i]==0 for i in range(3))]
            needed.append(ids)
    counts=[0]*len(needed)
    for i in range(13):
        if all(x>=2 for x in counts):break
        if all(counts[ix]>=2 or any(min(values[t][i])<0 for t in ids if t in corner) for ix,ids in enumerate(needed)):continue
        coeff=[[sum(z*values[h][i][j] for h,z in row) for j in range(12)] for row in B]
        for ix,ids in enumerate(needed):
            if counts[ix]<2 and all(min(coeff[t][j] for t in ids)>=0 and max(coeff[t][j] for t in ids)>0 for j in range(12)):
                counts[ix]+=1
    if all(x>=2 for x in counts):stats[0]+=1;return
    if rem<=0:
        stats[2]+=1
        if stats[2]<=2:
            z=[sum(w for w in (min(r)>0 for r in values[h])) for h in corner]
            print('unresolved',[(float(F(p[0],p[2])),float(F(p[1],p[2]))) for p in K],z,counts,flush=True)
        return
    stats[1]+=1
    a,b,c=K;x,y,z=[tuple(i+j for i,j in zip(p,q)) for p,q in [(a,b),(b,c),(c,a)]]
    for child in [(a,x,z),(b,y,x),(c,z,y),(x,y,z)]:tri_test(child,ctx,rem-1,stats)
def run(d,u,v,maxdepth=4):
    n=RES[:d]+RES[d+1:];off=[dot(x,x) for x in n];nn=[[dot(a,b) for a in n] for b in n];stats=[0,0,0];nc=0
    domain=[]
    for row in represent(d):
        r=(row[u],row[v],sum(row)-row[u]-row[v]);z=lcm(*(F(x).denominator for x in r))
        domain.append(clean(tuple(int(z*x) for x in r)))
    domain=list(set(domain))
    for poly,records in cells(d,u,v):
        H,C,tris=geom(records);ctx=(n,off,u,v,H,C,tris,nn,domain);nc+=1
        for i in range(1,len(poly)-1):
            K=[poly[0],poly[i],poly[i+1]]
            if det(*K):tri_test(K,ctx,maxdepth,stats)
    print(d,u,v,'cells',nc,'covered/subdivided/unresolved',*stats,flush=True);return stats
if __name__=='__main__':run(*map(int,sys.argv[1:]))
