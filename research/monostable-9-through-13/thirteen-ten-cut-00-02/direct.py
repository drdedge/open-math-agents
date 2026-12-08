"""Cap subtraction and direct retained-fan lower bounds on projected moments."""
from five_bounds import piece, volume, combinations, product, dot, sub

def retained_fan(faces,adj,group,edges):
    retained=tuple(i for i in range(len(faces)) if i not in group)
    local=[faces[p] for p in retained]+[(faces[p]&faces[q])|{12} for p,q in edges]
    apex=max(range(len(retained)),key=lambda i:sum(j in retained for j in adj[retained[i]]))
    direct=[]
    for facet in set.union(*local)-local[apex]:
        polygon=[i for i,f in enumerate(local) if facet in f]
        anchor=polygon[0]
        sides=[(i,j) for i,j in combinations(polygon[1:],2) if len(local[i]&local[j])==2]
        assert len(sides)==len(polygon)-2
        direct.extend((apex,anchor,i,j) for i,j in sides)
    return retained,direct

def build(ns,faces,adj,group,data,use_blockers):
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
    retained,direct=retained_fan(faces,adj,group,edges)
    projections={}
    base=[pts[p] for p in group]+[g[0] for g in gridpts]
    retained_base=[pts[p] for p in retained]+[g[0] for g in gridpts]
    increments=[sub(g[1],g[0]) for g in gridpts]
    offsets=[dot(a,pts[next(i for i,f in enumerate(faces) if k in f)]) for k,a in enumerate(ns)]
    def check(lo,hi,rays):
        choices=[[pts[p]] for p in group]+[[z[l],z[h]] for z,l,h in zip(gridpts,lo,hi)]
        bounds=[]
        for simplex in tris:
            cloud=[choices[t] for t in simplex]
            ds=[volume(*v) for v in product(*cloud)];low,high=min(ds),max(ds)
            bounds.append((simplex,max(0,low,-high),max(-low,high)))
        retained_choices=[[pts[p]] for p in retained]+choices[len(group):]
        direct_bounds=[]
        for simplex in direct:
            ds=[volume(*v) for v in product(*(retained_choices[t] for t in simplex))]
            low,high=min(ds),max(ds)
            direct_bounds.append((simplex,max(0,low,-high),max(-low,high)))
        def clear(b,v):
            if v not in projections:
                projections[v]=([dot(v,p) for p in base],[dot(v,d) for d in increments],dot(v,M),[dot(v,p) for p in retained_base])
            constants,slopes,center,retained_constants=projections[v]
            top=constants[:len(group)]+[z+s*(h if s>=0 else l) for z,s,l,h in zip(constants[len(group):],slopes,lo,hi)]
            value=4*b*W+center
            for ids,wl,wh in bounds:
                h=4*b+sum(top[i] for i in ids)
                value-=max(wl*h,wh*h)
            if value>0:return value
            bot=retained_constants[:len(retained)]+[z+s*(l if s>=0 else h) for z,s,l,h in zip(retained_constants[len(retained):],slopes,lo,hi)]
            total=0
            for ids,wl,wh in direct_bounds:
                lower=4*b+sum(bot[i] for i in ids)
                total+=min(wl*lower,wh*lower)
            return max(value,total)
        supports=[m for m in range(1,16) if all(any(m>>r&1 and rays[r][p]>0 for r in range(4)) for p in group)]
        def positive(terms):
            if any(val<0 for _,val in terms):return False
            return all(any(m&used==used and val>0 for used,val in terms) for m in supports)
        planes=[(r[20:23],r[23]) for r in rays]
        # Each possible failed strict clearance gives a directed blocker.
        blockers=[]
        for k,row in enumerate(criteria):
            mask=sum(1<<j for j,q in zip(sorted(adjacent[k]),row) if clear(*q)<=0)
            if k in active:
                a=ns[k];h=offsets[k];nn=dot(a,a)
                res=[]
                for r,(b,j) in enumerate(planes):
                    ab=dot(a,b)
                    res.append((1<<r,clear(nn*j-ab*h,tuple(ab*x-nn*y for x,y in zip(a,b)))))
                if not positive(res):mask|=1<<12
            blockers.append(mask)
        if blockers.count(0)>=2:return True
        if not use_blockers and blockers.count(0)==0:return False
        mask=0
        for k in active:
            b=ns[k];j=offsets[k];res=[]
            for r,(a,h) in enumerate(planes):
                for t in range(r,4):
                    c,l=planes[t]
                    ac=2*dot(a,c);ab=dot(a,b);cb=dot(c,b)
                    constant=ac*j-ab*l-cb*h
                    vec=tuple(ab*z+cb*x-ac*y for x,y,z in zip(a,b,c))
                    res.append(((1<<r)|(1<<t),clear(constant,vec)))
            if not positive(res):mask|=1<<k
        if not use_blockers:return mask==0
        blockers.append(mask)
        reach=[m | (1<<i) for i,m in enumerate(blockers)]
        for j in range(13):
            for i in range(13):
                if reach[i]>>j&1:reach[i]|=reach[j]
        return any(not (a&b) for a,b in combinations(reach,2))
    return check,edges
