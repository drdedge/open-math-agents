from leafheight349 import *
from math import floor,ceil
def trig(q):
 d=(1+q*q)**2;return (1-6*q*q+q**4)/d,4*q*(1-q*q)/d
def chart(o,lo,hi,zcap=None):
 n,E,R,G,cs=test(o,zcap) if zcap is not None else tm(o,[0]);rect=[]
 for i in range(lo,hi):
    a,b=F(i,1000),F(i+1,1000);ca,sa=trig(a);cb,sb=trig(b)
    nl=max(F(5,14),2/(3*(F(11873,10000)-cb-F(16,25)*sb)));nh=1/(1+a*a)**2
    if nl<=nh:rect.append((cb*nh,ca*nl,sb*nl,sa*nh,nl*nl,nh*nh))
 if not rect:return
 lower=[F(floor(min(v[i] for v in rect)*1000),1000) for i in (0,2,4)]
 upper=[F(ceil(max(v[i] for v in rect)*1000),1000) for i in (1,3,5)]
 z,e=[(a+b)/2 for a,b in zip(lower,upper)][:2]
 rr=max(max((v[0]-z)**2,(v[1]-z)**2)+max((v[2]-e)**2,(v[3]-e)**2)for v in rect)
 rad=F(ceil(rr*1000000),1000000);ca,sa=trig(F(lo,1000));cb,sb=trig(F(hi,1000))
 for _,s in cs:
    for k,a,b in zip([r.col(0,6),61,r.col(6,6)],lower,upper):
        R.extend([r.raw((1,s[k]),(-a,s[0])),r.raw((-1,s[k]),(b,s[0]))])
    R.append(r.raw((-1,s[r.col(6,6)]),(2*z,s[r.col(0,6)]),(2*e,s[61]),(rad-z*z-e*e,s[0])))
    R.append(r.raw((1,s[60]),(-1,s[61]),(ca/sa,s[r.col(0,5)]),(-ca/sa,s[r.col(0,6)])))
 return n,E,R,G,cs
if __name__=='__main__':
 o=sys.argv[1];zc=F(sys.argv[2]) if sys.argv[2]!='free' else None
 for l,h in zip((616,660,680,700,720,740,760,780,800),(660,680,700,720,740,760,780,800,821)):
    m=chart(o,l,h,zc)
    if m is None:print(l,h,'empty',flush=True);continue
    z=search(m);print(l,h,bool(z),flush=True)
    if z:Path(f'/tmp/w349angle-{o}-{sys.argv[2]}-{l}-{h}.gz').write_bytes(gzip.compress(json.dumps(z).encode()))
