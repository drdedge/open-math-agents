"""Exclude every positive affine thickness, common shear, and height over a rational eleven-gon."""
from exact_shear import *
from math import isqrt
D=2**25
def lo(x):return F((x*D).__floor__(),D)
def hi(x):return F((x*D).__ceil__(),D)
def sqrtup(x):return F(1+isqrt((x*D*D).__floor__()),D)
def intervalprod(x,y):
    q=[a*b for a in x for b in y];return min(q),max(q)
def unpack(r):
    d=r['den'];B=[tuple(F(x,d)for x in p)for p in r['polygon']];pairs=zip(B,B[1:]+B[:1]);pairs=list(pairs);A=sum(cross(p,q)for p,q in pairs)
    cent=tuple(sum(cross(p,q)*(p[i]+q[i])for p,q in pairs)/(3*A)for i in range(2))
    X=[sub(p,cent)for p in B];pairs=list(zip(X,X[1:]+X[:1]));C=[[sum(cross(p,q)*((p[i]+q[i])*(p[j]+q[j])+p[i]*p[j]+q[i]*q[j])for p,q in pairs)/(12*A)for j in range(2)]for i in range(2)]
    U=[];n0=[]
    for p,q in pairs:
        e=sub(q,p);n=(e[1],-e[0]);u=scale(n,1/dot(p,n));U.append(u);n0.append(n)
    return X,C,U
def div(tri):
    a,b,c=tri;i,j,k=[scale(add(x,y),F(1,2)) for x,y in [(a,b),(b,c),(c,a)]]
    return [(a,i,k),(i,b,j),(k,j,c),(i,j,k)]

def dirs(steps):
    for k in range(steps):
        x=F(k,steps);y=F(k+1,steps)
        for p,q in [((1,x),(1,y)),((1,-x),(1,-y)),((x,1),(y,1)),((-x,1),(-y,1))]:
            yield p,q,1+x*x
def setup(r,steps):
    X,C,U=unpack(r);D=list(dirs(steps))
    gram=[[dot(u,v)for v in U]for u in U];lengths=[sqrtup(gram[i][i])for i in range(len(U))]
    angles=[[hi(max(abs(dot(u,p)),abs(dot(u,q)))**2/w)for u in U]for p,q,w in D]
    return X,C,U,gram,lengths,angles
def cell(K,V):
    X,C,U,G,lengths,angles=K
    cs=[tuple(dot(row,v)for row in C) for v in V];vr=[(min(z),max(z))for z in zip(*V)];cr=[(min(z),max(z))for z in zip(*cs)]
    vv=[intervalprod(v,c)for v,c in zip(vr,cr)];den=(1+max(F(0),sum(v[0]for v in vv)),1+sum(v[1]for v in vv))
    aps=[intervalprod((-v[1],-v[0]),(1/den[1],1/den[0]))for v in vr]
    ds=[[1-dot(u,c)for u in U]for c in cs];loH=[min(s)for s in zip(*ds)];hiH=[max(s)for s in zip(*ds)]
    assert min(loH)>0
    rad=hi(max(s/h for s,h in zip(lengths,loH))+sqrtup(sum(max(abs(x),abs(y))**2 for x,y in aps)))
    tau=[]
    for i,u in enumerate(U):
        if any(max(G[i][j]*h[i]-G[i][i]*h[j]for h in ds)>=0 for j in range(len(U))if j!=i):
            tau.append(-1);continue
        floor=G[i][i]/hiH[i]-sum(intervalprod((x,x),y)[1]for x,y in zip(u,aps))
        tau.append(lo((floor/rad)**2) if floor>0 else -1)
    return min(sum(m<t for m,t in zip(orientation,tau)) for orientation in angles)
def go(r):
    K=setup(r,12);U=K[2];leaves=[]
    for i,u in enumerate(U):
        stack=[(((F(0),F(0)),scale(u,-1),scale(U[(i+1)%len(U)],-1)),'')]
        while stack:
            V,p=stack.pop();w=cell(K,V)
            if w>=2:leaves.append((i,p,w));continue
            if len(p)>=7:raise RuntimeError(('unresolved',i,p,w))
            stack.extend((v,p+str(j))for j,v in enumerate(div(V)))
    return leaves
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    r=dict(den=10000,polygon=[[10000,0],[8413,5406],[4154,9096],[-1423,9898],[-6549,7557],[-9595,2817],[-9595,-2817],[-6549,-7557],[-1423,-9898],[4154,-9096],[8413,-5406]])
    c=go(r);print(len(c),'slope triangles;',len(list(dirs(12))),'shear direction intervals;',max(len(p)for i,p,w in c),'maximum subdivision depth',flush=True)
    assert len(c)==140 and max(len(p) for _,p,_ in c)==2
    geom(dict(**r,slope=[0,0]))
