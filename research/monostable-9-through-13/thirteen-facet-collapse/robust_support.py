"""Bound the projection of the moving centroid in each actual slack direction."""
from robust_pair import *
def setup_full():
    row=json.loads(Path(__file__).with_name('paired_control.json').read_text())
    p=row['feet'][:];del p[row['drop']]
    _,c,vertices,full=verify(p)
    w=[tuple(x-y for x,y in zip(v,c)) for v in vertices]
    r=[max(abs(v[j]) for v in w) for j in range(3)]
    a=[[F(q,dot(n,n)-dot(n,c)) for q in n] for n in p]
    return a,r,w

def certify(a,r,vs,ids,t):
    e=3*t
    # The centroid of the unknown added region lies in P/(1-e) by convexity.
    # Its volume fraction is at most 1-((1-e)/(1+e))^3.
    ratio=(1-((1-e)/(1+e))**3)/(1-e)
    # Scale coordinate components to the coordinate radii. The Gram entries
    # still refer to physical Euclidean dot products.
    A=[[x*y for x,y in zip(n,r)] for n in a]
    W=[[x/y for x,y in zip(v,r)] for v in vs]
    # All subsequent quantities are enclosed in outward dyadic intervals.
    D=2**90
    def interval(q):return (F((q*D).__floor__(),D),F((q*D).__ceil__(),D))
    # Normalize physical sizes to make the fixed dyadic precision meaningful.
    B=[[interval(x*10**10) for x in n] for n in a]
    invr=[interval(F(10**10,z)) for z in r]
    V=[[interval(z)for z in v] for v in W]
    AV=[[inner([interval(z)for z in a],v) for v in V]for a in A]
    def ab(x):return max(abs(x[0]),abs(x[1]))
    def ub(x,y,t):return sum(ab(z)*k[1]*t for z,k in zip(x,y))
    for i in (2,9):
        n=B[i];su=inner(n,n);ti=t if i in ids else F(0)
        dw=sum(z[1]**2 for z in invr)
        du=2*ub(n,invr,ti)+ti**2*dw
        for j,m in enumerate(B):
            if i==j:continue
            tj=t if j in ids else F(0);b=inner(n,m)
            db=ub(m,invr,ti)+ub(n,invr,tj)+ti*tj*dw
            # Linear terms in the fixed-centroid slack combine before bounding;
            # the pure quadratic term -|delta_i|^2 only helps.
            change=ub([add(x,neg(mul(point(2),y))) for x,y in zip(m,n)],invr,ti)+ub(n,invr,tj)+ti*tj*dw
            base=b[1]-su[0]+change
            high=0
            for v,aj,ai in zip(V,AV[j],AV[i]):
                norm=sum(map(ab,v))
                approx=add(mul(su,aj),neg(mul(b,ai)))[1]
                err=du*ab(aj)+db*ab(ai)+((su[1]+du)*tj+(ab(b)+db)*ti)*norm
                high=max(high,approx+err)
            if base+ratio*high>=0:return False
    return True
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for replay.")
    normals, radii, vertices = setup_full()
    assert certify(normals, radii, vertices, set(range(13)), F(1,1500))
    print("All 39 independent normalized plane coefficients, radius 1/1500, stable facets 2 and 9 throughout")
