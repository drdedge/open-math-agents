from tentmatrix import *
from tentmatrix import model as full
def model(p,j,ls,order,q):
    n,E,R,G,cones=full(p,j,ls,order,q)
    subset={0,j,*q,p[j-1]};cs=[]
    for d,packed in cones:
        if d<=10 or d%10:
            cs.append((d,packed))
            continue
        keep=[i for i in range(d) if i%10 in subset]
        cs.append((len(keep),[packed[b*(b+1)//2+a] for k,b in enumerate(keep) for a in keep[:k+1]]))
    return n,E,R,G,cs
