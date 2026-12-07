from fractions import Fraction as F
from math import lcm,gcd
from moment_base import dot,vector,sum_forms as add
def ingredients(keys,j,probe,coeffs):
    from moment_base import probes
    ws=probes(j)
    assert type(probe)is int and 0<=probe<len(ws)
    ray,p=ws[probe];D=dot(ray,vector(p));e=dot(ray,coeffs);c=sum(coeffs.values())
    K={tuple(key):i for i,key in enumerate(keys)}
    def v(k,i,j):
        if k+1 in (i,j):return {}
        return {K[k,min(i,j),max(i,j)]:1}
    def mult(s,r):return {45*k+t:a*b for k,a in s.items() for t,b in r.items()}
    def q(k):return add(*[(a*b,v(k,i+1,h+1)) for i,a in coeffs.items() for h,b in coeffs.items()])
    H=v(p,0,0);S=add(*[(a,v(p,0,i+1))for i,a in coeffs.items()])
    P=add((c,D),(-1,e))
    total=add(*[(1,q(k))for k in range(9)])
    return [mult(q(p),D),mult(S,P),mult(H,P),mult(S,D),mult(H,D),mult(total,D),D,e,c]
def make(keys,j,spec):
    kind,r,coeff,u,z=spec
    assert kind in [0,1] and isinstance(coeff,list) and len(coeff)==2 and all(type(i)is int for i in coeff)
    assert any(coeff)
    m=ingredients(keys,j,r,{i:a for i,a in enumerate(coeff) if a})
    T,SP,HP,SD,HD,total,D,e,c=m;u,z=F(u),F(z)
    if kind==0:
        R=add((8,T),(2,SP),(-2*u,HP),(-18*z,SD),(u*u+9*z*z,HD))
    else:
        R=add((3,total),(z*z-9*c*c,D),(-2*z,e))
    den=lcm(*(F(v).denominator for v in R.values()))
    return {k:int(den*v)for k,v in R.items() if v}
