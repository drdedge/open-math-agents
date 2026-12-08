"""Linear outer model for exact products in the shared facet centroid rays."""
from pathlib import Path
from fractions import Fraction as F
from functools import cache
import gzip,json,sys
prefix='foot'
metadata={}
root=Path(__file__).resolve().parents[1];source=root/'ten-gram-supports'
sys.path.insert(0,str(source))
import box_lift as B
from box_lift import coord,add,pairs,col,D
from optimized import tighten
oldbuild=B.build
def get(p):return json.loads(gzip.decompress(p.read_bytes()))
trees={int(k):tuple(v)for k,v in json.loads((source/'targets.json').read_bytes()).items()}
allowed=set(map(tuple,json.loads(Path(__file__).with_name('targets.json').read_bytes()).values()))
def model(p,j,labels,segments):
    n,eq,rs,groups=oldbuild(p,j,labels,segments)
    bounds=tighten(p,j,B.intervals(p,j),segments)
    X=coord(0);c=F(10,27);sources=[*labels,-1]
    M={};Y={}
    for h,grp in zip(sources,groups):
        for k,(t,vs) in zip([k for k in range(10)if k!=h],grp):
            M[h,k]=t
            for q,y in enumerate(vs):Y[h,k,col(q,k)]=y
    def wt(h,k):return coord(M[h,k])if (h,k)in M else {}
    def prod(h,k,a,b):
        nonlocal n
        if (h,k)not in M:return {}
        t=col(a,b)
        if t==0:return wt(h,k)
        if (h,k,t)in Y:return coord(Y[h,k,t])
        y=coord(n);Y[h,k,t]=n;n+=1
        l,u=bounds[min(a,b),max(a,b)];cap=F(1,4)if h<0 else c
        x=coord(t);w=wt(h,k)
        rs.extend((add((1,y),(-l,w)),add((u,w),(-1,y)),add((1,y),(-cap,x),(-u,w),(cap*u,X)),add((cap,x),(l,w),(-cap*l,X),(-1,y))))
        return y
    ps=B.paths(p)
    rays=[(0,0,1),(0,j,-1)]
    rays.extend((i,p[i-1],1)for i in range(1,10)if all(len(q)<len(ps[i])or i in q for q in ps))
    for a,k,s in rays:
        for h in labels:
            hd=prod(-1,k,a,k);hg=prod(-1,k,a,h);mu=prod(h,k,a,k)
            rs.extend((add((3*s,mu),(-s,hd),(s,hg)),add((9*s,hd),(-3*s,mu),(-s,hg))))
    # Every axial product belongs to a common mass partition. The sum is X0h.
    for h in range(10):
        eq.append(add((-1,coord(col(0,h))),*[(1,prod(-1,k,0,h))for k in range(10)]))
    for i in labels:
        for k in range(10):
            rs.append(add((16,X),(-25,wt(-1,k)),(-25,wt(i,k))))
    metadata.clear();metadata.update(M=M,Y=Y,rays=rays)
    return n,eq,rs,groups
def check(p,j,ls,z,segments):
    B.build=model
    try:return B.check(p,j,ls,z,segments)
    finally:B.build=oldbuild
def check_search(p,j,ls,z,segments):
    return check(p,j,ls,z,segments)
def main(do_check):
    here=Path(__file__).resolve().parent;ids=list(map(int,sys.argv[2:]))
    if not ids:ids=[t for t in trees if trees[t]in allowed]
    from verify import covered,marked
    if not do_check:
        import box_search as solver
        solver.build=model;solver.check=check_search
    for t in ids:
        p=trees[t];assert p in allowed
        s=here/f'{prefix}-{t}.gz';saved=get(s)if s.exists()else{}
        seen=set();closed=set();remain=[]
        for j,path in enumerate(B.paths(p)):
            sig=marked(p,j)
            if len(path)<=4 or sig in seen:continue
            seen.add(sig)
            r=source/'ranges'/f'{t}-{j}.gz'
            segments=get(r) if r.exists() else [];ls=list(range(10))
            if str(j)in saved:
                if do_check:assert check(p,j,ls,saved[str(j)],segments)
                closed.add(j);continue
            if not do_check:
                z=solver.run(p,j,ls,segments)
                if z:
                    saved[str(j)]=z;s.write_bytes(gzip.compress(json.dumps(saved,separators=(',',':')).encode(),mtime=0))
                    closed.add(j);continue
            remain.append(j)
        print(t,'closed',sorted(closed),'open',remain,'FULL' if covered(p,closed)else '',flush=True)
if __name__=='__main__':main(sys.argv[1]=='check')
