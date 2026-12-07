from itertools import combinations
from moment_base import dot,vector,sum_forms as add

def rows(keys,probes,labels):
    K={tuple(k):i for i,k in enumerate(keys)}
    def h(k,a,b):
        if k+1 in (a,b):return {}
        return {K[k,min(a,b),max(a,b)]:1}
    def P(h,g):return {45*k+t:v*w for k,v in h.items()for t,w in g.items()}
    out=[]
    for ray,k in probes:
        D=dot(ray,vector(k));H=h(k,0,0)
        for i,j in combinations(labels,2):
            if k in (i,j):continue
            S=h(k,0,i+1);U=h(k,0,j+1);T=h(k,i+1,j+1)
            e=add((1,D),(-1,dot(ray,vector(i))));d=add((1,D),(-1,dot(ray,vector(j))))
            for f in (0,1):
                for g in (0,1):
                    Sf=add((4*f,H),(1-2*f,S));Ug=add((4*g,H),(1-2*g,U))
                    E=add((4*f,D),(1-2*f,e));V=add((4*g,D),(1-2*g,d))
                    mixed=add((16*f*g,H),(4*g*(1-2*f),S),(4*f*(1-2*g),U),((1-2*f)*(1-2*g),T))
                    out.append(add((4,P(mixed,D)),(-1,P(Sf,V)),(-1,P(Ug,E))))
    return out
