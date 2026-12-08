from arms349 import *
from angle349 import trig
from math import floor,ceil
def chart(o,lo,hi):
 n,E,R,G,cs=arms(o); rect=[]
 for i in range(lo,hi):
    a,b=F(i,1000),F(i+1,1000);ca,sa=trig(a);cb,sb=trig(b)
    nl=max(sb/3-ca/4,2/(3*(F(11873,10000)-cb-F(16,25)*sb)));nh=1/(1+a*a)**2
    if nl<=nh:rect.append((cb*nh,ca*nl,sb*nl,sa*nh,nl*nl,nh*nh))
 if not rect:return
 lower=[F(floor(min(v[i] for v in rect)*1000),1000) for i in (0,2,4)]
 upper=[F(ceil(max(v[i] for v in rect)*1000),1000) for i in (1,3,5)]
 z,e=[(a+b)/2 for a,b in zip(lower,upper)][:2]
 rr=max(max((v[0]-z)**2,(v[1]-z)**2)+max((v[2]-e)**2,(v[3]-e)**2)for v in rect)
 rad=F(ceil(rr*1000000),1000000);ca,sa=trig(F(lo,1000));cb,sb=trig(F(hi,1000))
 for _,s in cs:
    w=s[0];Z=lambda i:s[r.col(0,i)]
    for k,a,b in zip([r.col(0,6),61,r.col(6,6)],lower,upper):
        R.extend([r.raw((1,s[k]),(-a,w)),r.raw((-1,s[k]),(b,w))])
    R.append(r.raw((-1,s[r.col(6,6)]),(2*z,Z(6)),(2*e,s[61]),(rad-z*z-e*e,w)))
    R.append(r.raw((-1,Z(5))))
    # Vertex-edge dot products: along E for both root ancestors. At each
    # supporting slope use a rational Young upper bound on (m²n)^(1/3).
    nn=F(floor(min(v[4] for v in rect)**.5*10000),10000)
    # n upper suffices in the negative cube-root term; derivative wrt n positive.
    for v in (F(1,2),F(3,5),F(7,10),F(4,5),F(9,10)):
        # (m² n)^(1/3) <= m²/(3v²)+2v*sqrt(n)/3 via AM-GM,
        # while n>=nn and replacing n by nn in increasing expression is valid.
        import math
        sqrtup=F(math.isqrt(int(nn*10**10))+1,10**5)
        R.append(r.raw((sa,s[58]),(ca,Z(3)),(1/v**2,s[r.col(3,3)]),(-4*nn+2*v*sqrtup,w)))
    # m <= m²/(2v)+v/2.  x z4 lower with x>=-ca since z4>0.
    for v in (F(1,2),F(3,5),F(7,10),F(4,5),F(9,10)):
        R.append(r.raw((sa,s[59]),(ca,Z(4)),(1/(2*v),s[r.col(4,4)]),(-2*nn+v/2,w)))
 return n,E,R,G,cs
if __name__=='__main__':
 for o in sys.argv[1:]:
    for l,h in zip((616,665,715,765),(665,715,765,821)):
        m=chart(o,l,h);v=search(m);print(o,l,h,bool(v),flush=True)
        if v:Path(f'/tmp/v349chart-{o}-{l}-{h}.gz').write_bytes(gzip.compress(json.dumps(v).encode()))
