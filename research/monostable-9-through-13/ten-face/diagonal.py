"""Search all positive diagonal metrics by exact polygon clipping."""
from slice import centered,N,dot
from itertools import combinations
from collections import Counter
from math import gcd
import sys
def coeffs(ids,off):
    q=off[0]
    den=[v/q for v in off]
    from math import lcm
    scale=lcm(*(v.denominator for v in den))
    h=[int(scale*v) for v in den]
    rows=[]
    for ii,i in enumerate(ids):
        row=[]
        for jj,j in enumerate(ids):
            if ii==jj:continue
            c=tuple(N[i][k]*(N[j][k]*h[ii]-N[i][k]*h[jj]) for k in range(3))
            if max(c)<=0 and min(c)<0:continue
            d=gcd(*c) or 1
            row.append(tuple(v//d for v in c))
        rows.append(row)
    return sorted(rows,key=len)
def cut(poly,c):
    ds=[dot(p,c) for p in poly]
    if min(ds)>=0:return poly
    if max(ds)<0:return ()
    out=[]
    for j,b in enumerate(poly):
        a=poly[j-1];da=ds[j-1];db=ds[j]
        if (da<0<db) or (db<0<da):
            p=tuple(abs(db)*x+abs(da)*y for x,y in zip(a,b))
            g=gcd(*p);out.append(tuple(x//g for x in p))
        if db>=0:out.append(b)
    if any(all(p[k]==0 for p in out) for k in range(3)):return ()
    return tuple(dict.fromkeys(out))
def find(rows,poly,used):
    if not rows:return tuple(map(sum,zip(*poly)))
    choices=[]
    for i,row in enumerate(rows):
        parts=[]
        for c in row:
            p=cut(poly,c)
            if p==poly:break
            if p:parts.append(p)
        else:
            choices.append((i,parts))
    if not choices:return tuple(map(sum,zip(*poly)))
    i,parts=min(choices,key=lambda e:len(e[1]))
    rest=[rows[j] for j,_ in choices if j!=i]
    if not used:
        w=find(rest,poly,True)
        if w:return w
    for p in parts:
        w=find(rest,p,used)
        if w:return w
if __name__=='__main__':
    counts=Counter()
    for ids in combinations(range(14),10):
        off=centered(ids)
        if off is None:counts['unbounded']+=1;continue
        w=find(coeffs(ids,off),((1,0,0),(0,1,0),(0,0,1)),False)
        if w:print('candidate',ids,w,flush=True)
        counts['candidate' if w else 'excluded']+=1
    print(counts)
