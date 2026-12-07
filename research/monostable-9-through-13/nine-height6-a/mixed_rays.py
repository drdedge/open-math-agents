"""Exact facet and volume covariance tangents for signed functions of several slacks."""
from itertools import combinations
from moment_base import dot, sum_forms as add, vector

def mixed_ray_rows(keys, probes, selected):
    lookup={tuple(k):i for i,k in enumerate(keys)}
    def prod(h,form):
        return {45*k+i:a*b for k,a in h.items() for i,b in form.items()}
    def var(p,i,j):
        # The p-th slack vanishes on facet p.
        if p+1 in (i,j):return {}
        return {lookup[p,min(i,j),max(i,j)]:1}
    out=[]
    for i,j in combinations(selected,2):
        for sign in (-1,1):
            coeff={i:1,j:sign}
            c=1+sign
            def q(p):
                return add(*[(wx*wy,var(p,x+1,y+1)) for x,wx in coeff.items() for y,wy in coeff.items()])
            total=add(*[(1,q(p)) for p in range(9)])
            for ray,p in probes:
                D=dot(ray,vector(p))
                e=dot(ray,coeff)
                point=add((c,D),(-1,e))
                H=var(p,0,0); S=add(*[(w,var(p,0,x+1)) for x,w in coeff.items()])
                TD=prod(q(p),D);SD=prod(S,D);HD=prod(H,D)
                SP=prod(S,point);HP=prod(H,point)
                # u,z are integers; their signs are unrestricted.
                mrange=range(-4,5) if sign<0 else range(9)
                for u in mrange:
                    for z in mrange:
                        out.append(add((8,TD),(2,SP),(-2*u,HP),(-18*z,SD),(u*u+9*z*z,HD)))
                # 3D sum(T_f) >= 9c²D + e²/D. z/2 is a tangent point.
                for z in (range(-9,10) if sign<0 else range(-12,5)):
                    out.append(add((12,prod(total,D)),(z*z-36*c*c,D),(-4*z,e)))
    return out
