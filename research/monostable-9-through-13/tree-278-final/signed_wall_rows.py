"""Generate rank-one tests of signed degree-two facet Christoffel bounds."""
from itertools import combinations_with_replacement
def rows(keys,specs,slacks):
    ids={tuple(x):k for k,x in enumerate(keys)}
    tri=list(combinations_with_replacement(range(9),2));which={ij:t for t,ij in enumerate(tri)}
    ls=[0]+[i+1 for i in slacks]
    for face,direction in specs:
        assert 0<=face<9 and len(direction)==len(ls)*9 and all(type(v)is int for v in direction)
        bypair={}
        for h,v in enumerate(direction):
            for l,w in enumerate(direction[h:],h):
                a,b=sorted((ls[h//9],ls[l//9]))
                t=which[tuple(sorted((h%9,l%9)))]
                z=(a,b,t);bypair[z]=bypair.get(z,0)+(1 if h==l else 2)*v*w
        out={}
        def add(k,t,v):
            index=45*k+t;out[index]=out.get(index,0)+v
        for (i,j,t),val in bypair.items():
            add(0,t,42*val)
            for k in range(9):
                key=ids.get((k,i,j))
                if key is not None:add(key,t,(21 if k!=face else -29)*val)
        yield out

def blocks(keys,face,slacks):
    ids={tuple(x):k for k,x in enumerate(keys)}
    labels=[0]+[i+1 for i in slacks]
    def one(a,b):
        i,j=sorted((a,b));coeff={0:42}
        for k in range(9):
            key=ids.get((k,i,j))
            if key is not None:coeff[key]=21 if k!=face else -29
        return coeff
    return [[one(a,b) for b in labels] for a in labels]
