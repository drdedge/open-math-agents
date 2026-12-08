from fractions import Fraction as F
from itertools import combinations
from functools import cache
from verify_near import det,dot,cross
RES=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
@cache
def represent(drop):
    ns=RES[:drop]+RES[drop+1:];rr=[]
    for its in combinations(range(len(ns)),3):
        a,b,c=[ns[i] for i in its];d=det(a,b,c)
        if not d:continue
        cof=(cross(b,c),cross(c,a),cross(a,b))
        for h,m in enumerate(ns):
            if h in its:continue
            w=[F(dot(m,x),d) for x in cof]
            if min(w)>=0:
                r=[F(0)]*len(ns)
                for i,s in zip(its,w):r[i]=s*dot(ns[i],ns[i])
                r[h]=-dot(m,m);rr.append(tuple(r))
    return set(rr)
def clip(poly,row):
    if not poly:return []
    a,b,c=row
    def val(p):return a*p[0]+b*p[1]+c
    out=[];p=poly[-1];vp=val(p)
    for q in poly:
        vq=val(q)
        if vp*vq<0:out.append(tuple((x*vq-y*vp)/(vq-vp) for x,y in zip(p,q)))
        if vq>=0:out.append(q)
        p,vp=q,vq
    return out
def allowed(drop,u,v):
    # Work in the projectively normalized simplex (s,t,r), with s+t+r=1.
    # Actual support ratios are ±t/s and ±r/s, s>0.
    polys=[]
    for sg in [1,-1]:
        for sh in [1,-1]:
            poly=[(F(0),F(0)),(F(1),F(0)),(F(0),F(1))]
            for row in represent(drop):
                z=sum(row)-row[u]-row[v]
                poly=clip(poly,(sg*row[u]-z,sh*row[v]-z,z))
                if len(poly)<3:break
            if len(poly)>=3:polys.append((sg,sh,poly))
    return polys
if __name__=='__main__':
    for d in (1,9,10):
        for i,j in combinations(range(13),2):
            z=allowed(d,i,j);print(d,i,j,[(a,b,len(p),min(float(1-x-y) for x,y in p)) for a,b,p in z],flush=True)
