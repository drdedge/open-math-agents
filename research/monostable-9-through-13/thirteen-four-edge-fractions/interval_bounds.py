"""Exact interval certification for realizable four-vertex cutting-plane masks."""
from itertools import combinations,product
from pathlib import Path
import sys
D=Path(__file__).resolve().parent
research=D.parent
sys.path.insert(0,str(research/'thirteen-four-vertex-cuts'))
import sandwich
four_replay=sys.modules['replay']
sys.modules['replay']=sandwich.base
sys.path.insert(0,str(research/'thirteen-edge-cuts'))
from bounds import sub,dot,cross,det,moments,volume
sys.modules['replay']=four_replay

def piece(faces,adj,group):
    edges=[(p,q) for p in group for q in sorted(adj[p]) if q not in group]
    n=len(group)
    assert n==4 and len(edges) in (4,6)
    local=[faces[p] for p in group]+[(faces[p]&faces[q])|{12} for p,q in edges]
    # A fixed removed vertex strictly faces the cap polygons not containing it.
    apex=max(range(n),key=lambda i:sum(j in group for j in adj[group[i]]))
    tris=[]
    for f in set.union(*local)-local[apex]:
        poly=[i for i,fs in enumerate(local) if f in fs];anchor=poly[0]
        sides=[(i,j) for i,j in combinations(poly[1:],2) if len(local[i]&local[j])==2]
        assert len(sides)==len(poly)-2
        tris.extend((apex,anchor,i,j) for i,j in sides)
    active={}
    for f in set.union(*(faces[p] for p in group)):
        tips=[k for k in range(n,len(local)) if f in local[k]]
        assert len(tips)==2;active[f]=tips
    return edges,tris,active
def verify(ns,faces,adj,group,data,depth,coplanar=False,maxnodes=None):
    pts,W,M,criteria,grid=data
    edges,tris,active=piece(faces,adj,group)
    gridpts=[[tuple((x*(grid-k)+y*k)//grid for x,y in zip(pts[a],pts[b])) for k in range(grid+1)] for a,b in edges]
    # Only surviving original sides can bound the retained polygon.
    adjacent=[set() for _ in ns]
    for a,linked in adj.items():
        for b in linked:
            if a>=b or (a in group and b in group):continue
            i,j=faces[a]&faces[b];adjacent[i].add(j);adjacent[j].add(i)
    criteria=[[row[k] for k,j in enumerate(t for t in range(len(ns)) if t!=i) if j in adjacent[i]]
              for i,row in enumerate(criteria)]
    count=0
    quads=list(combinations(range(len(edges)),4)) if coplanar else []
    projections={}
    base=[pts[p] for p in group]+[g[0] for g in gridpts]
    increments=[sub(g[1],g[0]) for g in gridpts]
    def check(lo,hi):
        nonlocal count
        count+=1
        choices=[[pts[p]] for p in group]+[[z[l],z[h]] for z,l,h in zip(gridpts,lo,hi)]
        # Every four actual tips lie in the cutting plane. At a box corner the
        # determinant is exact, and the determinant is affine in each tip.
        # Check strict sign also on those box faces belonging to (0,1]^k.
        for quad in quads:
            positive=negative=True
            allowed_positive=allowed_negative=True
            for sides in product((0,1),repeat=4):
                vs=[gridpts[k][h if side else l] for k,side in zip(quad,sides)
                    for l,h in [(lo[k],hi[k])]]
                z=volume(*vs)
                if z<0:positive=False
                if z>0:negative=False
                if all(side or lo[k]>0 for k,side in zip(quad,sides)):
                    if z<=0:allowed_positive=False
                    if z>=0:allowed_negative=False
                if not (positive and allowed_positive or negative and allowed_negative):break
            if positive and allowed_positive or negative and allowed_negative:return True
        bounds=[]
        for simplex in tris:
            cloud=[choices[t] for t in simplex]
            ds=[volume(*v) for v in product(*cloud)];low,high=min(ds),max(ds)
            bounds.append((simplex,max(0,low,-high),max(-low,high)))
        def clear(b,v):
            if v not in projections:
                projections[v]=([dot(v,p) for p in base],[dot(v,d) for d in increments],dot(v,M))
            constants,slopes,center=projections[v]
            top=constants[:len(group)]+[z+s*(h if s>=0 else l) for z,s,l,h in zip(constants[len(group):],slopes,lo,hi)]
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
                sides=[dot(v,pts[q])+off for q in group if k in faces[q]]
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
        if level==depth or maxnodes is not None and count>=maxnodes:return False
        k=level%len(edges);mid=(lo[k]+hi[k])//2;assert lo[k]<mid<hi[k]
        return dfs(lo,hi[:k]+[mid]+hi[k+1:],level+1) and dfs(lo[:k]+[mid]+lo[k+1:],hi,level+1)
    return dfs([0]*len(edges),[grid]*len(edges),0),count
