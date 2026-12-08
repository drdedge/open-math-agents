"""Three normalized removed-vertex gap charts for path clipping planes."""
import itertools,json,math,sys,importlib.util
from pathlib import Path
import numpy as np
from sympy import ZZ
from sympy.polys.rings import ring
import intervals as q
from bounds import dot,sub,cross,det
from distance_charts import tensor
from cut_bernstein import split
spec=importlib.util.spec_from_file_location('triplecensus',q.repo/'thirteen-three-vertex-cuts/replay.py')
census=importlib.util.module_from_spec(spec);spec.loader.exec_module(census)
R,x,y,t=ring('x,y,t',ZZ)
def sign_sample(ns,bs,vertices,faces,adj,path,edges,tris):
    n,h=census.cut_plane(vertices,adj,faces,path,ns,bs,1)
    gap=[dot(n,p)-h for p in vertices];tips=[]
    for a,b in edges:
        f=gap[a]/(gap[a]-gap[b]);assert 0<f<1
        tips.append(tuple(v+f*(u-v) for v,u in zip(vertices[a],vertices[b])))
    loc=[vertices[p] for p in path]+tips;signs=[]
    for o,a,b,c in tris:
        d=det(sub(loc[a],loc[o]),sub(loc[b],loc[o]),sub(loc[c],loc[o]));assert d
        signs.append(1 if d>0 else -1)
    return signs
def positive(f,sides,tops,omit):
    low=f.min()
    if low:return low>0
    choices=[[slice(None)]+([0] if lo else [])+([-1] if hi else []) for lo,hi in sides]
    for tup in itertools.product(*choices):
        if omit and tops[0] and tops[1] and tup[0]==-1 and tup[1]==-1:continue
        if np.max(f[tup])<=0:return False
    return True

def make(ns,bs,vertices,faces,adj,path,data,corner=None,tip=1,edge_tests=False,first_contact=False,ratio_chart=None):
    pts,W,M,_,_=data;edges,tris,active=q.piece(faces,adj,path);signs=sign_sample(ns,bs,vertices,faces,adj,path,edges,tris)
    A,B,C=[pts[k] for k in path]
    face,=set.intersection(*(faces[p] for p in path));nf=ns[face]
    first,last=active[face];ui,vi=first-3,last-3
    omit=edges[ui][1]==edges[vi][1]
    if corner is None:
        dx,dy=x,y
        sides=[(False,True)]*3
    else:
        assert omit and corner in (0,1)
        alpha,beta=x,y
        if ratio_chart is not None:
            assert ratio_chart in (0,1)
            alpha,beta=(x,x*y) if ratio_chart==0 else (x*y,x)
        dx,dy=(1-alpha,1-alpha*beta) if corner==0 else (1-alpha*beta,1-alpha)
        sides=[(False,ratio_chart==1),(False,True),(False,True)]
        omit=ratio_chart==1
    assert edges[ui][0]==path[0] and edges[vi][0]==path[2]
    a,c=sub(A,B),sub(C,B)
    U=tuple(v+dx*d for v,d in zip(a,sub(pts[edges[ui][1]],A)))
    V=tuple(v+dy*d for v,d in zip(c,sub(pts[edges[vi][1]],C)))
    n0=cross(nf,sub(V,U))
    if corner is not None:n0=[k.exquo(alpha) for k in n0]
    gb=-dot(n0,U)
    degree=max(sum(i) for i in gb)
    sig=sum(int(v)<<(degree-sum(i)) for i,v in gb.items());assert sig
    if sig<0:n0=[-k for k in n0];gb=-gb
    g=math.gcd(*(int(c) for f in [*n0,gb] for c in f.values()))
    n0=[k.quo_ground(g) for k in n0];gb=gb.quo_ground(g)
    tail=path[tip]; edge=next(idx for idx,(i,j) in enumerate(edges) if i==tail and idx not in (ui,vi));e3=sub(pts[edges[edge][1]],pts[tail]);ge=gb+dot(n0,sub(pts[tail],B))
    d=-dot(nf,e3);assert d>0
    tilt=ge+t*dot(n0,e3);ni=[d*t*k+tilt*v for k,v in zip(n0,nf)];gap=d*t*gb
    g=math.gcd(*(int(c) for f in [*ni,gap] for c in f.values()));ni=[k.quo_ground(g) for k in ni];gap=gap.quo_ground(g)
    ns2=list(ns)+[ni];scale=dot(ns[face],B)//bs[face]
    assert scale*bs[face]==dot(ns[face],B)
    offsets=[b*scale-dot(n,B) for n,b in zip(ns,bs)]+[-gap]
    local=[[R(int(k)) for k in sub(pts[i],B)] for i in path];den=[R(1)]*3;physical=[]
    for idx,(tail,end) in enumerate(edges):
        v=sub(pts[end],pts[tail]);base=sub(pts[tail],B)
        if idx==ui:num,dd=dx,R(1)
        elif idx==vi:num,dd=dy,R(1)
        elif idx==edge:num,dd=t,R(1)
        else:
            num,dd=dot(ni,base)+gap,-dot(ni,v)
            g=math.gcd(*(int(c) for f in [num,dd] for c in f.values()))
            num=num.quo_ground(g);dd=dd.quo_ground(g)
            physical.append(tensor(dd-num))
        den.append(dd);local.append([u*dd+num*j for u,j in zip(base,v)])
    ds=[i for i in range(3,8) if den[i]!=1]
    def remprod(used):
        return math.prod(den[i]**(2-used.count(i)) for i in ds)
    common=remprod([]);mass=W*common;moment=[(v-4*W*b)*common for v,b in zip(M,B)]
    for (_,a,b,c),s in zip(tris,signs):
        ids=[a,b,c];v=s*det(local[a],local[b],local[c]);mass-=v*remprod(ids)
        for j in ids:
            k=v*remprod(ids+[j]);moment=[m-k*pj for m,pj in zip(moment,local[j])]
    # All original-plane projected margins are constant combinations of
    # the four homogeneous centroid polynomials. A common Bernstein degree
    # preserves these linear combinations.
    hom=[4*mass,*moment]
    gcd=math.gcd(*(int(c) for f in hom for c in f.values()))
    if gcd>1:hom=[f.quo_ground(gcd) for f in hom]
    deg=tuple(max(max(idx[k] for idx in f) for f in hom) for k in range(3))
    bh=[lift(f,deg) for f in hom]
    Hb=[bh[0]*b-dot(n,bh[1:]) for n,b in zip(ns,offsets)]
    h=[hom[0]*b-dot(n,hom[1:]) for n,b in zip(ns2,offsets)]
    # Test the necessary retained-side sign at every other original vertex.
    for k,pt in enumerate(pts):
        if k not in path:
            retained=-dot(ni,sub(pt,B))-gap
            physical.append(tensor(retained))
            if first_contact:
                full=R.zero
                for (a,b,c),co in retained.items():full+=co*x**a*y**b
                physical.append(tensor(full))
    neighbors=[set(range(13))-{i} for i in range(13)]
    if edge_tests:
        neighbors=[set() for _ in range(13)]
        for a,linked in adj.items():
            for b in linked:
                if a>=b or (a in path and b in path):continue
                i,j=faces[a]&faces[b]
                neighbors[i].add(j);neighbors[j].add(i)
        for i in active:
            neighbors[i].add(12);neighbors[12].add(i)
    rows=[];known=0
    for i,n in enumerate(ns):
        nn=dot(n,n);row=[];impossible=False
        for j,v in enumerate(ns):
            if j not in neighbors[i]:continue
            f=nn*Hb[j]-dot(n,v)*Hb[i]
            if f.max()<=0:impossible=True;break
            if not positive(f,sides,[True]*3,omit):row.append((j,primitive(f)))
        if impossible:continue
        j=12
        if j in neighbors[i]:
            f=tensor(nn*h[j]-dot(n,ni)*h[i])
            if f.max()<=0:continue
            if not positive(f,sides,[True]*3,omit):row.append((j,f))
        if not row:known+=1
        rows.append((i,row))
        if known==2:return rows,[],omit,sides
    row=[];nn=dot(ni,ni)
    for j,n in enumerate(ns):
        if j not in neighbors[12]:continue
        f=tensor(nn*h[j]-dot(ni,n)*h[12])
        if f.max()<=0:return rows,physical,omit,sides
        if not positive(f,sides,[True]*3,omit):row.append((j,f))
    rows.append((12,row))
    return rows,physical,omit,sides

def primitive(a):
    g=math.gcd(*a.flat)
    return a//g if g>1 else a

def lift(f,d):
    a=np.zeros(tuple(k+1 for k in d),dtype=object)
    for k,c in f.items():a[k]=int(c)
    for k,n in enumerate(d):
        ax=np.moveaxis(a,k,0);v=ax.copy();scale=math.lcm(*(math.comb(n,j) for j in range(n+1)))
        for i in range(n+1):ax[i]=sum(v[j]*(math.comb(i,j)*scale//math.comb(n,j)) for j in range(i+1))
    return a
def sinks(rows):
    graph={i:{j for j,f in r} for i,r in rows}
    # Any terminal strongly connected component entirely within this candidate
    # graph contains a strict stable face: take its closest support plane.
    active=set(graph)
    while True:
        keep={i for i in active if graph[i]<=active}
        if keep==active:break
        active=keep
    reaches={}
    for i in active:
        seen={i};todo=[i]
        while todo:
            j=todo.pop();n=graph[j]-seen;seen.update(n);todo.extend(n)
        reaches[i]=frozenset(seen)
    return sum(all(reaches[j]==g for j in g) for g in set(reaches.values()))

def prove(rows,phys,omit,root_sides,depth=21,maxnodes=4000):
    count=0
    def dfs(rows,phys,sides,tops,level,known):
        nonlocal count
        count+=1
        if any(a.max()<0 for a in phys):return True
        pending=[]
        for i,row in rows:
            if any(a.max()<=0 for j,a in row):continue
            miss=[(j,a) for j,a in row if not positive(a,sides,tops,omit)]
            if not miss:
                known+=1
                if known==2:return True
            else:pending.append((i,miss))
        if known+sinks(pending)>=2:return True
        if count>maxnodes or level==depth or len(pending)+known<2:return False
        k=level%3;half=[(i,[(j,split(a,k)) for j,a in r]) for i,r in pending];pp=[split(a,k) for a in phys]
        for side in (0,1):
            b=list(sides);l,h=sides[k];b[k]=(l,True) if side==0 else (True,h)
            top=list(tops);top[k]=top[k] and side==1
            if not dfs([(i,[(j,a[side]) for j,a in r]) for i,r in half],[a[side] for a in pp],b,top,level+1,known):return False
        return True
    return dfs(rows,phys,root_sides,[True]*3,0,0),count
