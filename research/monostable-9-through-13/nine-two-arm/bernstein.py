"""Bernstein facet and volume slack moments and their divergence identities."""
from moment_base import ix, sum_forms as add, dot, vector

def config(name):
    for piece in name.split('_'):
        if piece.startswith('p'):return int(piece[1:])
    return 0

def keys_for(name):
    p=config(name)
    if not p:return []
    return [('B',k,b) for k in range(10) for b in range(p+1) if k!=0 or b==0]

def extend(name,keys,K,pos,identities):
    p=config(name)
    if not p:return [],[]
    def b(k,j):
        key=('B',k,j)
        return {K[key]:1} if key in K else {}
    def var(*idx):return {K[idx]:1} if idx in K else {}
    def combine(terms):return add(*terms)
    def mult(h,g):return {45*k+i:x*y for k,x in h.items() for i,y in g.items()}
    def deriv(k,j):
        return add((p-j+1,b(k,j-1)),(2*j-p,b(k,j)),(-j-1,b(k,j+1)))
    extra_eq=[];extra_ineq=[]
    for key in keys_for(name):pos.append({K[key]:1})
    identities.append(add(*[(1,b(9,j)) for j in range(p+1)],(-1,{0:1})))
    for k in range(9):
        identities.append(add(*[(1,b(k,j)) for j in range(p+1)],(-1,var(k,0,0))))
        identities.append(add(*[(4*j,b(k,j)) for j in range(1,p+1)],(-p,var(k,0,1))))
        identities.append(add(*[(16*j*(j-1),b(k,j)) for j in range(2,p+1)],(-p*(p-1),var(k,1,1))))
    for j in range(p+1):
        identities.append(add(*[(4,b(k,j)) for k in range(9)],(-4*(3+j),b(9,j)),(4*(j+1),b(9,j+1)),(1,deriv(9,j))))
        for a in range(9):
            extra_eq.append(add(*[(4,mult(b(k,j),{ix(a,k):1})) for k in range(9)],(1,mult(deriv(9,j),{ix(a,0):1}))))
    # Off facet 7, a ray reaches this facet exactly at t_v=(1+1/D)/4.
    D={ix(0,7):-1};DX=add((1,D),(1,{ix(0,0):1}))
    for j in range(p+1):
        A=add((2+j,b(7,j)),(-j-1,b(7,j+1)))
        extra_ineq.append(add((4,mult(A,D)),(-1,mult(deriv(7,j),DX))))
    return extra_eq,extra_ineq
