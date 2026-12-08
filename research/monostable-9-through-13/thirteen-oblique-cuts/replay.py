"""Exact stability certificates for vertex cuts of twelve-facet Reshetov controls."""
from pathlib import Path
import sys,itertools,math,json
from math import prod
from fractions import Fraction as F
if not __debug__:
    raise RuntimeError('Run with Python assertions enabled (omit -O).')
sys.path.insert(0,str(Path(__file__).resolve().parent))
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'thirteen-construction'))
from exact import N,dot,cross,det
def sub(a,b):return tuple(x-y for x,y in zip(a,b))
def geom(ns,bs):
    assert min(bs)>0
    assert any(det(*triple) for triple in itertools.combinations(ns,3))
    for a,b in itertools.combinations(ns,2):
        ray=cross(a,b)
        if any(ray):
            sides=[dot(n,ray) for n in ns]
            assert min(sides)<0<max(sides)
    pts={}
    for ix in itertools.combinations(range(len(ns)),3):
        a,b,c=[ns[i] for i in ix];d=det(a,b,c)
        if not d:continue
        p=tuple(F(dot([bs[i] for i in ix],v),d) for v in zip(cross(b,c),cross(c,a),cross(a,b)))
        gaps=[h-dot(n,p) for n,h in zip(ns,bs)]
        if min(gaps)>=0:pts[p]=set(i for i,g in enumerate(gaps) if not g)
    w=0;m=[0]*3
    for i in range(len(ns)):
        v=[p for p in pts if i in pts[p]]
        assert len(v)>=3
        mid=tuple(sum(z)/len(v) for z in zip(*v))
        edges=[(a,b) for a,b in itertools.combinations(v,2) if len(pts[a]&pts[b])==2]
        assert len(edges)==len(v)
        for a,b in edges:
            h=abs(det(mid,a,b));w+=h
            for k in range(3):m[k]+=h*(a[k]+b[k]+mid[k])/4
    return pts,w,m
def bern(x):
    return [sum(x[j]*F(math.comb(i,j),math.comb(4,j)) for j in range(i+1)) for i in range(5)]
def synchronized(ns,bs,pts,w,m,p,nbr):
    ds=[sub(q,p) for q in nbr];z=abs(det(*ds));s=tuple(map(sum,zip(*ds)))
    assert 0<z<w
    a=cross(sub(nbr[1],nbr[0]),sub(nbr[2],nbr[0]))
    if dot(a,ds[0])>0:a=tuple(-x for x in a)
    b=dot(a,p);d=dot(a,ds[0]);assert d<0
    assert all(dot(a,q)<=b+d for q in pts if q!=p)
    normal=ns+[a]
    # Coefficients of (offset-normal.center) times six times volume.
    hs=[]
    for n,h,k in zip(normal,bs+[b],[0]*len(ns)+[d]):
        hs.append(bern([h*w-dot(n,m),k*w,0,z*(dot(n,p)-h),z*(dot(n,s)/4-k)]))
    def split(f):
        # Integer de Casteljau subdivision scaled by 2^4.
        left=[];right=[]
        while f:
            left.append(f[0]<<(len(f)-1));right.append(f[-1]<<(len(f)-1))
            f=[a+b for a,b in zip(f,f[1:])]
        return left,right[::-1]
    rows=[]
    for i,n in enumerate(normal):
        row=[]
        for j,v in enumerate(normal):
            if i==j:continue
            nn=dot(n,n);nv=dot(n,v)
            f=[nn*y-nv*x for x,y in zip(hs[i],hs[j])]
            scale=math.lcm(*(x.denominator for x in f))
            row.append([int(x*scale) for x in f])
        rows.append(row)
    def prove(rows,depth):
        good=0;uncertain=[]
        for row in rows:
            if any(max(f)<=0 for f in row):continue
            if all(min(f)>=0 for f in row):good+=1
            else:uncertain.append(row)
        if good>=2:return good
        if depth==0 or not uncertain:return good
        # Keep inherited globally stable faces. Demand strict inequalities at
        # the shared midpoint, where nonnegative Bernstein tests on open halves
        # alone would not cover a possible isolated degeneracy.
        midpoint=good+sum(all(sum(x*math.comb(4,k) for k,x in enumerate(f))>0 for f in row) for row in uncertain)
        if midpoint<2:return midpoint
        divided=[[split(f) for f in row] for row in uncertain]
        return min(midpoint,*(good+prove([[pair[side] for pair in row] for row in divided],depth-1) for side in (0,1)))
    return prove(rows,8)
def unequal(ns,bs,pts,w,m,p,nbr,direct):
    ds=[sub(q,p) for q in nbr];z=abs(det(*ds));c=[x/w for x in m]
    # At fractions t, let f=(Z product(t))/(W-Z product(t)).
    # Each coordinate of (c_cut-c) is bounded by interval arithmetic on
    # f * (c-P-sum(t_i d_i)/4).
    def check(lo,hi):
        fl=z*prod(lo)/(w-z*prod(lo));fh=z*prod(hi)/(w-z*prod(hi))
        box=[]
        for k in range(3):
            xs=[c[k]-p[k]-sum(max(d[k]*u,d[k]*v) for d,u,v in zip(ds,lo,hi))/4,
                c[k]-p[k]-sum(min(d[k]*u,d[k]*v) for d,u,v in zip(ds,lo,hi))/4]
            bounds=[v*f for v in xs for f in (fl,fh)];box.append((c[k]+min(bounds),c[k]+max(bounds)))
        tips=[tuple(x+y*t for x,y in zip(p,d)) for d,t in zip(ds,hi)]
        n=cross(sub(tips[1],tips[0]),sub(tips[2],tips[0]))
        if dot(n,ds[0])>0:n=tuple(-x for x in n)
        h=dot(n,tips[0]);stable=0
        for i,ni in enumerate(ns):
            nn=dot(ni,ni)
            for j,(nj,hj) in enumerate(zip(ns+[n],bs+[h])):
                if i==j:continue
                nv=dot(ni,nj);v=[nv*x-nn*y for x,y in zip(ni,nj)]
                if direct:
                    vd=[dot(v,d) for d in ds];cp=dot(v,sub(c,p))
                    xl=cp-sum(max(d*u,d*t) for d,u,t in zip(vd,lo,hi))/4
                    if nn*hj-nv*bs[i]+dot(v,c)+min(fl*xl,fh*xl)<=0:break
                elif nn*hj-nv*bs[i]+sum(min(x*l,x*u) for x,(l,u) in zip(v,box))<=0:break
            else:
                stable+=1
                if stable==2:return True
        return False
    # Dyadic boxes partition the cube, including all shared boundaries.
    zero=F(0);one=F(1)
    def prove(lo,hi,depth):
        if check(lo,hi):return True
        if depth==0:return False
        k=(depth-1)%3;mid=(lo[k]+hi[k])/2
        return prove(lo,hi[:k]+[mid]+hi[k+1:],depth-1) and prove(lo[:k]+[mid]+lo[k+1:],hi,depth-1)
    return prove([zero]*3,[one]*3,9 if direct else 3)

def main():
    from cut_bernstein import make,verify
    hist={};refinements=[]
    for ij in itertools.combinations(range(14),2):
        ns=[n for i,n in enumerate(N) if i not in ij];bs=[dot(n,n) for n in ns]
        pts,w,m=geom(ns,bs);assert len(pts)==20
        for p,faces in pts.items():
            nbr=[q for q in pts if p!=q and len(pts[q]&faces)==2]
            assert len(nbr)==len(faces)==3
            args=(ns,bs,pts,w,m,p,nbr)
            n=synchronized(*args);assert n>=2
            hist[n]=hist.get(n,0)+1
            if not (unequal(*args,False) or unequal(*args,True)):
                ok,stats=verify(make(ns,bs,w,m,p,nbr),36)
                assert ok
                refinements.append([list(ij),sorted(faces),stats[0]])
    assert sum(hist.values())==1820 and len(refinements)==12
    print(json.dumps(dict(synchronized=hist,unrestricted_certified=1820,bernstein_refinements=refinements),indent=2))
if __name__=='__main__':main()
