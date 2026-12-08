"""Shared centered cone fractions H, per-column weights W, and W <= 4H."""
from verify_cap import N,D,col,equalities
def build(labels,tree):
    off,eq=equalities(labels)
    def identity(coeff):
        for j in range(D):eq.append({D*k+j:w for k,w in coeff.items()})
    mass=list(range(off,off+N));off+=N
    identity({0:-1,**dict.fromkeys(mass,1)})
    for j in range(N):eq.append({D*mass[k]+col(j,k):1 for k in range(N)})
    for h in mass:
        identity({0:-1,h:4,off:1});off+=1
    for index,i in enumerate(labels):
        for k in range(N):
            if k==i:continue
            w=1+2*(N-1)*index+k-int(k>i)
            identity({w:1,mass[k]:-4,off:1});off+=1
    return off,eq
