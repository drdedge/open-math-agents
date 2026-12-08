"""Uniform-centroid certificates over arbitrary clipping planes cutting a three-vertex path."""
from pathlib import Path
from itertools import combinations,product
import sys,json,ast
D=Path(__file__).resolve().parent
repo=D.parent
if not __debug__:raise RuntimeError('Run with assertions enabled.')
sys.path.insert(0,str(repo/'thirteen-edge-cuts'))
from bounds import sub,dot,cross,det,base_control,volume
def piece(faces,adj,path):
    crossing=[(p,q) for p in path for q in sorted(adj[p]) if q not in path]
    assert len(crossing)==5
    local=[faces[p] for p in path]+[(faces[p]&faces[q])|{12} for p,q in crossing]
    tris=[]
    for f in set.union(*local)-local[1]:
        poly=[i for i,fs in enumerate(local) if f in fs];h=poly[0]
        pair=[(i,j) for i,j in combinations(poly[1:],2) if len(local[i]&local[j])==2]
        assert len(pair)==len(poly)-2
        tris.extend((1,h,i,j) for i,j in pair)
    active={}
    for f in set.union(*(faces[p] for p in path)):
        tips=[k for k in range(3,8) if f in local[k]]
        assert len(tips)==2;active[f]=tips
    return crossing,tris,active
def verify(ns,faces,adj,path,data,depth):
    pts,W,M,criteria,grid=data
    edges,tris,active=piece(faces,adj,path)
    gridpts=[[tuple((x*(grid-k)+y*k)//grid for x,y in zip(pts[a],pts[b])) for k in range(grid+1)] for a,b in edges]
    count=0
    projections={}
    base=[pts[p] for p in path]+[g[0] for g in gridpts]
    increments=[sub(g[1],g[0]) for g in gridpts]
    def check(lo,hi):
        nonlocal count
        count+=1
        choices=[[pts[p]] for p in path]+[[z[l],z[h]] for z,l,h in zip(gridpts,lo,hi)]
        bounds=[]
        for simplex in tris:
            cloud=[choices[t] for t in simplex]
            ds=[volume(*v) for v in product(*cloud)];low,high=min(ds),max(ds)
            bounds.append((simplex,max(0,low,-high),max(-low,high)))
        def clear(b,v):
            if v not in projections:
                projections[v]=([dot(v,p) for p in base],[dot(v,d) for d in increments],dot(v,M))
            constants,slopes,center=projections[v]
            top=constants[:3]+[z+s*(h if s>=0 else l) for z,s,l,h in zip(constants[3:],slopes,lo,hi)]
            value=4*b*W+center
            for ids,wl,wh in bounds:
                h=4*b+sum(top[i] for i in ids)
                value-=max(wl*h,wh*h)
            return value>0
        stable=0
        for k,row in enumerate(criteria):
            if not all(clear(*q) for q in row):continue
            if k in active:
                s,t=active[k];a=choices[s][-1];b=choices[t][-1];v=cross(ns[k],sub(b,a));off=-dot(v,a)
                sides=[dot(v,pts[q])+off for q in path if k in faces[q]]
                assert min(sides)*max(sides)>=0
                cutside=max(sides,key=abs)
                if cutside==0:continue
                if cutside>0:off=-off;v=tuple(-x for x in v)
                if not clear(off,v):continue
            stable+=1
            if stable==2:return True
        return False
    def dfs(lo,hi,level):
        if check(lo,hi):return True
        if level==depth:return False
        k=level%5;mid=(lo[k]+hi[k])//2;assert lo[k]<mid<hi[k]
        return dfs(lo,hi[:k]+[mid]+hi[k+1:],level+1) and dfs(lo[:k]+[mid]+lo[k+1:],hi,level+1)
    return dfs([0]*5,[grid]*5,0),count
def close():
    s=(repo/'thirteen-three-vertex-cuts/REPLAY.txt').read_text()
    return set((tuple(ij),tuple(path)) for ij,path in ast.literal_eval(next(l.split(':',1)[1] for l in s.splitlines() if 'primary controls as' in l)))
