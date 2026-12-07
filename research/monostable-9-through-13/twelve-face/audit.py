"""Exact axial affine-family check for pair deletions in Reshetov's plane set."""
from fractions import Fraction as Q
from itertools import combinations
from collections import Counter
import json
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'monostable-eight'/'monostable'))
from reshetov_check import dot,cross,det

N=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),
   (1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),
   (0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
B=list(map(lambda n:dot(n,n),N))

def body(keep):
    for i,j in combinations(keep,2):
        ray=cross(N[i],N[j])
        prods=[dot(ray,N[k]) for k in keep]
        if any(ray) and min(prods)*max(prods)>=0:
            return None
    active={}
    for ids in combinations(keep,3):
        a,b,c=(N[i] for i in ids)
        d=det(a,b,c)
        if d==0: continue
        cols=(cross(b,c),cross(c,a),cross(a,b))
        v=tuple(Q(sum(B[h]*u[s] for h,u in zip(ids,cols)),d) for s in range(3))
        sl=[B[i]-dot(N[i],v) for i in keep]
        if min(sl)>=0: active[v]={i for i,z in zip(keep,sl) if z==0}
    total=0
    mom=[0,0,0]
    for i in keep:
        f=[v for v in active if i in active[v]]
        assert len(f)>=3
        ctr=tuple(sum(c)/len(f) for c in zip(*f))
        edges=[(u,v) for u,v in combinations(f,2) if len(active[u]&active[v])>=2]
        assert len(edges)==len(f)
        for u,v in edges:
            w=abs(det(ctr,u,v))
            assert w>0
            total+=w
            for k in range(3): mom[k]+=w*(ctr[k]+u[k]+v[k])
    return [v/(4*total) for v in mom]

def rows(keep,c):
    h={i:B[i]-dot(N[i],c) for i in keep}
    return {i:[[N[i][k]*(h[j]*N[i][k]-h[i]*N[j][k]) for k in range(3)] for j in keep if j!=i] for i in keep}

def sweep(r,axis):
    # Intersect all strict half-lines for each face, then count interval coverage.
    events={}
    start=0
    for inequalities in r.values():
        lo=Q(0)
        hi=None
        for coef in inequalities:
            a=coef[axis]
            b=sum(coef)-a
            if a>0: lo=max(lo,-b/a)
            elif a<0: hi=-b/a if hi is None else min(hi,-b/a)
            elif b<=0: hi=lo;break
        if hi is not None and hi<=lo: continue
        if lo==0: start+=1
        else: events.setdefault(lo,[0,0])[1]+=1
        if hi is not None: events.setdefault(hi,[0,0])[0]+=1
    count=start
    best=count
    boundary=count
    for _,(end,begin) in sorted(events.items()):
        count-=end
        boundary=min(boundary,count)
        count+=begin
        best=min(best,count)
    return min(best,boundary)

def main():
    results=[]
    for removed in combinations(range(14),2):
        keep=[i for i in range(14) if i not in removed]
        c=body(keep)
        r=rows(keep,c) if c else None
        results.append(dict(deleted=removed,axial_minima=[sweep(r,k) for k in range(3)] if r else None, original=sum(all(sum(q)>0 for q in f) for f in r.values()) if r else None))
    Path(__file__).with_name('results.json').write_text(json.dumps(results,indent=2)+'\n')
    print(Counter(None if x['axial_minima'] is None else min(x['axial_minima']) for x in results))
if __name__=='__main__': main()
