"""Verify a neighborhood where both stable faces survive independent facet perturbations."""
from verify_controls import verify,dot,F
from itertools import product
from pathlib import Path
import json

def add(x,y):return x[0]+y[0],x[1]+y[1]
def mul(x,y):
    p=[a*b for a,b in product(x,y)];return min(p),max(p)
def neg(a):return -a[1],-a[0]
def point(v):return v,v
def inner(x,y):
    v=point(0)
    for a,b in zip(x,y):v=add(v,mul(a,b))
    return v

def setup():
    row=json.loads(Path(__file__).with_name('paired_control.json').read_text())
    p=row['feet'][:];del p[row['drop']]
    _,c,vertices,full=verify(p)
    r=[max(abs(v[j]-c[j]) for v in vertices) for j in range(3)]
    a=[[F(q,dot(n,n)-dot(n,c)) for q in n] for n in p]
    ids={2}
    for incident in vertices.values():
        if 2 in incident:ids.update(incident)
    assert len(ids)==9 and full['stable']==[2,9]
    return a,r,ids

def test(a,r,ids,t):
    e=3*t
    # All vertices in the original centered polytope have |x_k| <= r_k.
    # The perturbed body contains P/(1+e), is contained in P/(1-e),
    # and the inner body contributes exactly zero moment.
    o=1/(1-e)
    ratio=(1-( (1-e)/(1+e) )**3)*o
    c=[(-z*ratio,z*ratio) for z in r]
    A=[[(v-t/s,v+t/s) if i in ids else point(v) for v,s in zip(n,r)]for i,n in enumerate(a)]
    h=[add(point(1),neg(inner(n,c))) for n in A]
    if min(x[0] for x in h)<=0:return False
    for i in (2,9):
        norm=inner(A[i],A[i])
        for j in range(len(A)):
            if i==j:continue
            s=add(mul(h[i],inner(A[i],A[j])),neg(mul(h[j],norm)))
            if s[1]>=0:return False
    return True
if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for replay.")
    normals, half_extents, neighbors = setup()
    for moving in (neighbors, set(range(len(normals)))):
        for k in range(2, 80):
            if test(normals, half_extents, moving, F(1,2**k)):
                print(f"{len(moving)} independently moving planes, {3*len(moving)} coordinates, radius 2^-{k}, stable facets 2 and 9 throughout")
                break
        else:
            raise RuntimeError("No radius certified")
