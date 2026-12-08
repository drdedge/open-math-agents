from interval_bounds import *
def build(ns,faces,adj,group,data):
    pts,W,M,criteria,grid=data
    edges,tris,active=piece(faces,adj,group)
    class Edge:
        def __init__(self,a,b):
            self.base=a
            self.step=tuple((v-u)//grid for u,v in zip(a,b))
            assert tuple(u+grid*k for u,k in zip(a,self.step))==b
        def __getitem__(self,k):
            return tuple(u+k*v for u,v in zip(self.base,self.step))
    gridpts=[Edge(pts[a],pts[b]) for a,b in edges]
    # Only surviving original sides can bound the retained polygon.
    adjacent=[set() for _ in ns]
    for a,linked in adj.items():
        for b in linked:
            if a>=b or (a in group and b in group):continue
            i,j=faces[a]&faces[b];adjacent[i].add(j);adjacent[j].add(i)
    criteria=[[row[k] for k,j in enumerate(t for t in range(len(ns)) if t!=i) if j in adjacent[i]]
              for i,row in enumerate(criteria)]
    count=0
    projections={}
    base=[pts[p] for p in group]+[g[0] for g in gridpts]
    increments=[sub(g[1],g[0]) for g in gridpts]
    def check(lo,hi):
        nonlocal count
        count+=1
        choices=[[pts[p]] for p in group]+[[z[l],z[h]] for z,l,h in zip(gridpts,lo,hi)]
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
    return check,edges
