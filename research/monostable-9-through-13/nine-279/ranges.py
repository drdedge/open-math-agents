"""Facet slack rows from an attained zero and a second, explicitly known value."""
from moment_base import sum_forms as add, dot, vector
def scalar_rows(keys,edges):
    K={tuple(k):i for i,k in enumerate(keys)}
    out=[]
    def var(*k):return {K[k]:1}
    for p,j in edges:
        if (p,j+1,j+1) not in K:continue
        h=var(p,0,0);s=var(p,0,j+1);t=var(p,j+1,j+1)
        out.extend([add((8,h),(-3,s)),add((3,s),(-1,t))])
        for z in range(1,9):
            # 8 ht >= 9 (hs)^2 in normalized moments: tangent at z/3.
            out.append(add((8,t),(-6*z,s),(z*z,h)))
    return out

def ray_range_rows(keys,j,edges):
    K={tuple(k):i for i,k in enumerate(keys)}
    probes=[(vector(0),0),({0:-1},j)]+[(vector(i),i-1) for i in range(1,9)]
    out=[]
    def product(k,r):return {45*K[k]+a:b for a,b in r.items()}
    for ray,p in probes:
        D=dot(ray,vector(p))
        for k,l in edges:
            if k!=p or (p,l+1,l+1) not in K:continue
            d=add((1,D),(-1,dot(ray,vector(l))))
            T=product((p,l+1,l+1),D);S=product((p,0,l+1),D)
            H=product((p,0,0),D);point=product((p,0,0),d)
            for a in range(7):
                for b in range(1,9):
                    out.append(add((96,T),(24*b-108*a,S),(-16*b,point),(27*a*a+4*b*b,H)))
    return out
