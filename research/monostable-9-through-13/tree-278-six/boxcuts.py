"""Mass, first-moment and signed pair inequalities for the lifted simplex boxes."""
from itertools import combinations_with_replacement,product
from fractions import Fraction as F
from math import gcd,lcm
from moment_base import sum_forms as add
def options(keys,slacks):
    K={key:v for v,key in enumerate(keys)}
    X={0:1}
    def block(k,i,j):
        a,b=sorted((i,j))
        return {K[k,a,b]:1} if (k,a,b) in K else {}
    def tot(i,j):return add(*[(1,block(k,i,j))for k in range(9)])
    def clean(h):
        if not h:return {}
        den=lcm(*(F(c).denominator for c in h.values()))
        r={i:int(den*c)for i,c in h.items()};g=gcd(*r.values())
        return {i:c//g for i,c in r.items()}
    for i,j in combinations_with_replacement(slacks,2):
        M=tot(i+1,j+1)
        # Joint variance for nonnegative mean-one affine pairs.
        yield clean(add((4,M),(-1,tot(i+1,i+1)),(-1,tot(j+1,j+1)),(4,X)))
        for k in range(9):
            H=block(k,0,0);si=block(k,0,i+1);sj=block(k,0,j+1);T=block(k,i+1,j+1)
            if i==j:
                yield clean(add((10,X),(-9,si)))
                for a in (1,2,3,4,5,6,7):
                    t=F(a,8)
                    yield clean(add((12,X),(-(10+2*t)*(1-t),si),(-(10+2*t)*4*t/3,H)))
            for fi,fj in product((False,True),repeat=2):
                # f=a+b s_i, g=c+d s_j. 8 H E_F(fg) <= 15 E_P(fg).
                a,b=(4,-1) if fi else (0,1)
                c,d=(4,-1) if fj else (0,1)
                L=add((a*c,H),(b*c,si),(a*d,sj),(b*d,T))
                yield clean(add((15*(a*c+a*d+b*c)+6*b*d,X),(3*b*d,M),(-8,L)))

                # S(f)/Ef <= 10/9, and E_F(fg) lies between 2/3 and
                # 3/2 times the product of its two facet means.
                sf=add((a,H),(b,si));sg=add((c,H),(d,sj))
                bf=F(10,9)*(a+b);bg=F(10,9)*(c+d)
                yield clean(add((F(9,4),L),(-2*bf,sg),(-2*bg,sf),(2*bf*bg,X)))
                U=F(15,8)*((a+b)*(c+d)+F(3,5))
                yield clean(add((F(3,2)*bf,sg),(-F(3,4),L),(-U,H),(F(3,4)*U,X)))
                yield clean(add((F(3,2)*bg,sf),(-F(3,4),L),(-U,H),(F(3,4)*U,X)))
