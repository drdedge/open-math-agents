from fractions import Fraction as F
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
Q=10**6
def prove(rows,widths,D,depth):
 K=len(widths);assert K>0
 lo,hi=zip(*rows)
 d=F(1,3)
 def W(t):return t*t/2+2*D*t**3/3+D*D*t**4/4
 weights=[W(F(i+1,K))-W(F(i,K)) for i in range(K)]
 def H(s):return s*s/2-2*s**3/3+s**4/4
 assert len(rows)==721
 inv=[]
 for a in range(720):
    h=F(hi[a//depth],Q)**depth
    inv.append(max(1/h,-F(hi[a],Q)/D))
 result=F(0)
 for j in range(K):
    s=F(j,K);rr=[]
    for a in range(720):
        c=F(lo[a+1],Q);sn=F(hi[max(0,360-a-1,a-360)],Q)
        t=c/(d if c<0 else D)
        rr.append(max(inv[a],(inv[a]+s*t)/(1-s))/sn)
    radius=min(rr)
    denom=F(0)
    for i,weight in enumerate(weights):
        x=min(1,(F(widths[i],Q)/radius)/(1+d*F(i,K)))
        denom+=weight*x*(2-x)
    result+=(H(F(j+1,K))-H(s))/denom
 return result-D*D
