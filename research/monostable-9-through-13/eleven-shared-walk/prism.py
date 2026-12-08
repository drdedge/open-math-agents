"""Exact eleven-facet separation of diagonal and off-diagonal walk equations."""
from fractions import Fraction as Q
from itertools import permutations
def dot(a,b):return sum(x*y for x,y in zip(a,b))
def cross(p,q):return p[0]*q[1]-p[1]*q[0]
def tr(a):return list(zip(*a))
def mm(a,b):return [[dot(r,c) for c in tr(b)] for r in a]
def det3(r):return sum(((-1)**sum(p[i]>p[j] for i in range(3) for j in range(i+1,3)))*r[0][p[0]]*r[1][p[1]]*r[2][p[2]] for p in permutations(range(3)))
def null4(cols):
    w=[(-1)**i*det3([c for j,c in enumerate(cols) if i!=j]) for i in range(4)]
    assert any(w) and all(dot(w,t)==0 for t in tr(cols))
    return [x/max(map(abs,w)) for x in w]
def verify():
    p=[(2,-1),(2,Q(1,2)),(Q(3,2),Q(3,2)),(1,2),(-1,2),(-2,1),(-2,-1),(-1,-2),(1,-2)]
    p=[tuple(map(Q,q)) for q in p];edges=list(zip(p,p[1:]+p[:1]));s=sum(cross(x,y) for x,y in edges)
    g=[sum((x[d]+y[d])*cross(x,y) for x,y in edges)/(3*s) for d in range(2)]
    p=[(x-g[0],y-g[1]) for x,y in p];edges=list(zip(p,p[1:]+p[:1]))
    A=[];C=[];H=[];vertices=[]
    for i,(x,y) in enumerate(edges):
        n=(y[1]-x[1],x[0]-y[0]);h=dot(n,x)
        assert h>0 and all(dot(n,z)<h for z in p if z not in (x,y))
        A.append((n[0]/h,n[1]/h,0));C.append(((x[0]+y[0])/2,(x[1]+y[1])/2,0))
        H.append(2*cross(x,y)/(3*s));vertices.append([(*q,z) for q in (x,y) for z in [-1,1]])
    for z in [-1,1]:
        A.append((0,0,z));C.append((0,0,z));H.append(Q(1,6));vertices.append([(*q,z) for q in p])
    assert sum(H)==1 and all(0<h<Q(1,4) for h in H)
    M=[[H[j]*(1-dot(a,c)) for j,c in enumerate(C)] for a in A]
    u=null4([[h,h*c[0],h*c[1]] for h,c in zip(H[:4],C[:4])])+[0]*7
    v=[0]*4+null4([[Q(1),*a[:2]] for a in A[4:8]])+[0]*3
    N=[[x*y for y in v] for x in u];eps=Q(1,100000)
    L=[[m+eps*z for m,z in zip(a,b)] for a,b in zip(M,N)]
    Z=[[0]*11 for _ in H]
    assert mm(M,N)==mm(N,M)==mm(N,N)==Z
    assert mm(L,L)==mm(M,M)
    assert all(dot(H,c)==h for c,h in zip(tr(L),H))
    assert all(dot(H,c)==0 for c in tr(A))
    for i,a in enumerate(A):
        assert sum(L[i])==1 and L[i][i]==0
        assert all(dot(L[i],c)==-Q(x)/3 for x,c in zip(a,tr(A)))
        for j,h in enumerate(H):
            m=L[i][j]
            assert (i==j or m>0) and 0<=m<=min(4*h,Q(10,27))
            slacks=[1-dot(a,x) for x in vertices[j]]
            assert h*max(slacks)<=3*m<=h*(8+min(slacks))
    residual=[[3*z+L[i][j]-4*H[j] for j,z in enumerate(r)] for i,r in enumerate(mm(L,L))]
    assert residual==[[eps*z for z in r] for r in N] and any(any(r) for r in residual)
    assert all(residual[i][i]==0 for i in range(11))
    print('Verified rank-three eleven-facet prism, all caps, stationarity, all source means, and every facet vertex bound.')
    print('All walks of length at least two agree by MN=NM=N²=0. Off-diagonal (0,4) residual:',residual[0][4])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without optimization')
    verify()
