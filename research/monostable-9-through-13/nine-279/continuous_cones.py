"""LMIs enforcing the facet and covariance moment tangents in all directions simultaneously."""
from moment_base import probes,dot,vector,sum_forms as add
def cones(keys,selected,j):
    look={tuple(k):i for i,k in enumerate(keys)}
    def var(k,i,l):
        if k+1 in (i,l):return {}
        return {look[k,min(i,l),max(i,l)]:1}
    def prod(m,g):
        return {45*k+r:x*y for k,x in m.items() for r,y in g.items()}
    out=[]
    for w,p in probes(j):
        D=dot(w,vector(p))
        h=var(p,0,0)
        HD=prod(h,D)
        e=[dot(w,vector(i)) for i in selected]
        G=[add((1,D),(-1,u)) for u in e]
        s=[var(p,0,i+1) for i in selected]
        n=len(selected)
        A=[[{} for i in range(n+2)] for k in range(n+2)]
        B=[[{} for i in range(n+1)] for k in range(n+1)]
        for i,a in enumerate(selected):
            for l,b in enumerate(selected[:i+1]):
                A[l][i]=add((8,prod(var(p,a+1,b+1),D)),(1,prod(s[i],G[l])),(1,prod(s[l],G[i])))
                total=add(*[(1,var(k,a+1,b+1)) for k in range(9)])
                B[l][i]=add((3,prod(total,D)),(-9,D))
            A[i][n]=add((-1,prod(h,G[i])))
            A[i][n+1]=add((-9,prod(s[i],D)))
            B[i][n]=e[i]
        A[n][n]=HD
        A[n+1][n+1]=add((9,HD))
        B[n][n]=D
        out.extend((A,B))
        for i,a in enumerate(selected):
            if (p,a+1,a+10) not in look:continue
            mass=HD
            S=prod(s[i],D); T=prod(var(p,a+1,a+1),D)
            Z=prod({look[p,a+1,a+10]:1},D)
            b0=add((2,mass))
            b1=add((3,S),(-1,prod(h,G[i])))
            b2=add((4,T),(-2,prod(s[i],G[i])))
            b3=add((20,Z),(-3,prod(var(p,a+1,a+1),G[i])))
            out.extend(([[b1,b2],[{},b3]],[[add((4,b0),(-1,b1)),add((4,b1),(-1,b2))],[{},add((4,b2),(-1,b3))]]))
    return out
def row(A,d):
    r={}
    for j in range(len(d)):
        for i in range(j+1):
            c=(1 if i==j else 2)*d[i]*d[j]
            for k,v in A[i][j].items():r[k]=r.get(k,0)+c*v
    return {k:v for k,v in r.items() if v}
if __name__=='__main__':
    import numpy as np,sys
    from basis import model
    for name in sys.argv[1:]:
        stem=name.removesuffix('.npz').split('-')
        typ=stem[-2];j=int(stem[-1])
        x=np.load(name)['xs'].reshape(-1)
        mats=cones(model(j,typ)[0],list(map(int,typ[1:])),j)
        vals=[]
        for m in mats:
            a=np.array([[sum(v*x[k] for k,v in m[min(i,t)][max(i,t)].items()) for i in range(len(m))] for t in range(len(m))])
            vals.append(np.linalg.eigvalsh(a)[0])
        print(j,min(vals),vals)
