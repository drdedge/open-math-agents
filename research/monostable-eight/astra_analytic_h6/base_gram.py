from fractions import Fraction as Q
from math import lcm

N=8
E=tuple(tuple(int(i==j) for j in range(N)) for i in range(N))
EPSILON=Q(1,28000)


def twice(a,b):
    return tuple(tuple(x*v+y*u for u,v in zip(a,b,strict=True)) for x,y in zip(a,b,strict=True))


def form(weighted):
    den=lcm(*(w.denominator for w,_ in weighted))
    return tuple(tuple(sum((w*den).numerator*M[i][j]for w,M in weighted) for j in range(N))for i in range(N))


def add(a,b):
    return tuple(x+y for x,y in zip(a,b,strict=True))


def smoke(c):
    assert len(c)==N and any(c) and all(type(t)is int for t in c)


def s(k,a):return tuple(k*x for x in a)


def sub(a,b):return add(a,s(-1,b))


def pd(M):
    A=[list(row)for row in M]
    den=1
    for k in range(N):
        diag=A[k][k]
        if diag<=0:return False
        for i in range(k+1,N):
            for j in range(i,N):
                q,r=divmod(diag*A[i][j]-A[i][k]*A[k][j],den)
                assert not r
                A[i][j]=A[j][i]=q
        den=diag
    return True


def initial(parents):
    assert len(parents)==7 and all(type(p)is int and 0<=p<i for i,p in enumerate(parents,1))
    E00=twice(E[0],E[0])
    forms=[twice(E[i],sub(E[p],E[i]))for i,p in enumerate(parents,1)]
    depths=[0]
    for p in parents:depths.append(depths[p]+1)
    for i,p in enumerate(parents,1):
        forms.append(form([(Q(99),E00),(Q(-100),twice(E[i],E[i]))]))
        forms.append(form([(16/EPSILON**2,twice(E[i],E[i])),(Q(-1),E00)]))
        for j,d in enumerate(depths):
            if d<depths[i]-1:
                forms.append(twice(E[i],sub(E[i],E[j])))
            elif d==depths[i]-1 and j!=p:
                forms.append(twice(E[i],sub(E[p],E[j])))
        for j in range(i):
            u=sub(E[i],E[j])
            forms.append(form([(1/EPSILON**2,twice(u,u)),(Q(-1),E00)]))
    return forms
