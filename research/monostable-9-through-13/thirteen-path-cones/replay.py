"""Exact cutting-plane cone proof for two three-vertex paths on control (7,13)."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd, lcm, prod
from pathlib import Path
import sys

from sympy import ZZ
from sympy.polys.rings import ring

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent/'thirteen-path-cuts'))
import intervals as q
from bounds import cross, det, dot, sub
from trace_planes import sign_sample

R, *variable = ring('a,b,c,d', ZZ)
PATHS = ((7,9,17), (7,14,17))

def extreme_rays(vertices, path):
    directions = set()
    for i,j,k in combinations(range(len(vertices)), 3):
        n = cross(sub(vertices[j], vertices[i]), sub(vertices[k], vertices[i]))
        if not any(n):
            continue
        h = dot(n, vertices[i])
        values = [dot(n,u)-h for u in vertices]
        for sign in (1,-1):
            if any(sign*v < 0 if t in path else sign*v > 0 for t,v in enumerate(values)):
                continue
            coeff = [sign*Fraction(x) for x in (*n,h)]
            denominator = lcm(*(x.denominator for x in coeff))
            integral = [int(denominator*x) for x in coeff]
            divisor = gcd(*integral)
            directions.add(tuple(x//divisor for x in integral))
    assert len(directions)==6 and all(ray[-1]>0 for ray in directions)
    return sorted(directions)

def projection_margins(rays, path, ns, bs, vertices, faces, adj, data):
    pts,weight,first,_,_ = data
    scale = next(Fraction(a,b) for a,b in zip(pts[0],vertices[0]) if b)
    assert scale.denominator==1 and scale>0
    scale=int(scale)
    assert all(tuple(scale*u for u in v)==w for v,w in zip(vertices,pts))
    edges,triangles,_ = q.piece(faces,adj,path)
    signs=sign_sample(ns,bs,vertices,faces,adj,path,edges,triangles)
    # Set the four offsets equal by a positive rescaling of each ray.
    L=lcm(*(ray[3] for ray in rays))
    rays=[[z*(L//ray[3]) for z in ray] for ray in rays]
    n=[sum(t*ray[i] for t,ray in zip(variable,rays)) for i in range(3)]
    h=sum(t*ray[3] for t,ray in zip(variable,rays))*scale
    gaps=[dot(n,x)-h for x in pts]
    B=pts[path[1]]
    local=[tuple(R(int(z)) for z in sub(pts[k],B)) for k in path]
    denominators=[R(1)]*3
    for tail,end in edges:
        num=gaps[tail]
        denom=num-gaps[end]
        d=gcd(*(int(z) for poly in (num,denom) for z in poly.values()))
        assert d>0
        num,denom=num.quo_ground(d),denom.quo_ground(d)
        denominators.append(denom)
        local.append(tuple(z*denom+t*num for z,t in zip(sub(pts[tail],B),sub(pts[end],pts[tail]))))
    @cache
    def remaining(indices):
        return prod(denominators[k]**(2-indices.count(k)) for k in range(3,8))
    mass=weight*remaining(())
    moment=[(v-4*weight*b)*remaining(()) for v,b in zip(first,B)]
    for (origin,a,b,c),sign in zip(triangles,signs):
        assert origin==1
        ids=(a,b,c)
        volume=sign*det(local[a],local[b],local[c])
        mass-=volume*remaining(ids)
        for i in ids:
            factor=volume*remaining(ids+(i,))
            moment=[m-factor*z for m,z in zip(moment,local[i])]
    normals=[*ns,n]
    offsets=[s*scale-dot(a,B) for a,s in zip(ns,bs)]+[h-dot(n,B)]
    slack=[4*mass*s-dot(a,moment) for a,s in zip(normals,offsets)]
    rows={}
    targets=(5,9) if path==PATHS[0] else (5,9,12)
    for i in targets:
        a=normals[i]
        for j,b in enumerate(normals):
            if i==j or path==PATHS[1] and {i,j}=={5,12}:
                continue
            rows[i,j]=dot(a,a)*slack[j]-dot(a,b)*slack[i]
    return rows,gaps

def positive_on_support(polynomial, mask):
    # Restrict the homogeneous polynomial to the relative interior of this face.
    survives=False
    for mon,val in polynomial.items():
        if any(power and not (mask & (1<<i)) for i,power in enumerate(mon)):
            continue
        if val<0:
            return False
        survives |= val>0
    return survives

@cache
def verify_path(path):
    if not __debug__:
        raise RuntimeError('Enable assertions for verification.')
    path=tuple(path)
    assert path in PATHS
    ns,bs,pts,faces,adj,data=q.base_control((7,13))
    vertices=list(pts)
    # The homogeneous inequalities have no lineality.
    assert any(det(sub(vertices[j],vertices[0]),sub(vertices[k],vertices[0]),sub(vertices[l],vertices[0]))
               for j,k,l in combinations(range(1,len(vertices)),3))
    all_rays=extreme_rays(vertices,path)
    cells=strata=checks=0
    for rays in combinations(all_rays,4):
        # All sets of up to four rays occur in at least one of these 15 cells.
        rows,gaps=projection_margins(rays,path,ns,bs,vertices,faces,adj,data)
        cells+=1
        for mask in range(1,16):
            if any(not any((mask & (1<<i)) and gaps[k].coeff(t)>0 for i,t in enumerate(variable)) for k in path):
                continue
            strata+=1
            for pair,margin in rows.items():
                assert positive_on_support(margin,mask),(path,cells,mask,pair)
                checks+=1
    assert cells==15 and strata>0 and checks>0
    print(path,cells,'generator subsets,',strata,'physical supports,',checks,'strict projection checks',flush=True)
    return True

if __name__=='__main__':
    for path in PATHS:
        verify_path(path)
