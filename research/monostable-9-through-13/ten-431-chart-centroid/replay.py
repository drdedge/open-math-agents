"""Check an open thirty-coordinate centroid exclusion in every order of tree 431."""
from fractions import Fraction as F
from itertools import combinations, product
from pathlib import Path
import json
import sys

here = Path(__file__).resolve().parent
top = here.parent
sys.path.insert(0, str(top/"ten-gram-supports"))
from verify_space import check, cross, dot, sub

scale = 10**8
heights = [0,0,0,0,3*scale//10,0,0,0,scale,-scale]
probe = (-5,-2,0)
axes = range(3)


def face_hull(vertices, normal):
    # Project to the coordinates left by deleting the largest normal component.
    drop = max(axes,key=lambda j:abs(normal[j]))
    i,j = (j for j in axes if j!=drop)
    points=sorted(vertices,key=lambda x:(x[i],x[j]))
    def side(a,b,c):
        return (b[i]-a[i])*(c[j]-a[j])-(b[j]-a[j])*(c[i]-a[i])
    def chain(seq):
        result=[]
        for p in seq:
            while len(result)>=2 and side(result[-2],result[-1],p)<=0:
                result.pop()
            result.append(p)
        return result
    return chain(points)[:-1]+chain(reversed(points))[:-1]


def integrate(normals, orthant, side, shift):
    planes=[(tuple(a[j]+shift*orthant[j] for j in axes),scale) for a in normals]
    planes.extend((tuple(-s if i==j else 0 for j in axes),0)
                  for i,s in enumerate(orthant))
    planes.append((tuple(-side*x for x in probe),0))
    # Full-dimensional cells have no recession ray since each nonzero possible
    # extreme direction of the recession cone is cut off in both orientations.
    for (a,_),(b,_) in combinations(planes,2):
        ray=cross(a,b)
        if any(ray):
            projections=[dot(n,ray) for n,_ in planes]
            assert min(projections)<0<max(projections)
    faces=[set() for _ in normals]
    for (a,ha),(b,hb),(c,hc) in combinations(planes,3):
        bc,ca,ab=cross(b,c),cross(c,a),cross(a,b)
        den=dot(a,bc)
        if not den:
            continue
        num=tuple(ha*bc[j]+hb*ca[j]+hc*ab[j] for j in axes)
        if den<0:
            den=-den
            num=tuple(-v for v in num)
        slack=[h*den-dot(n,num) for n,h in planes]
        if min(slack)<0:
            continue
        v=tuple(F(x,den) for x in num)
        for i,active in enumerate(slack[:len(normals)]):
            if active==0:
                faces[i].add(v)
    vol=moment=F(0)
    for (n,_),vs in zip(planes,faces):
        if len(vs)<3:
            continue
        polygon=face_hull(vs,n)
        for b,c in zip(polygon[1:],polygon[2:]):
            a=polygon[0]
            # Fan each facet to the origin. The remaining planes pass through zero.
            mass=abs(dot(a,cross(b,c)))/6
            vol+=mass
            moment+=mass*(dot(probe,a)+dot(probe,b)+dot(probe,c))/4
    assert vol>0 and side*moment>0
    return vol,moment


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree,xy=json.loads((top/"ten-all-source/planar-data/431.json").read_text())
    ref=[(*p,z) for p,z in zip(xy,heights)]
    assert scale%20==0
    radius=scale//20
    positive=negative=vol_bound=F(0)
    for orthant in product((-1,1),repeat=3):
        for side in (-1,1):
            if max(s*side*w for s,w in zip(orthant,probe))<=0:
                continue
            vol,moment=integrate(ref,orthant,side,-radius)
            vol_bound+=vol
            if side<0:
                negative-=moment
            else:
                _,moment=integrate(ref,orthant,side,radius)
                positive+=moment
    excess=positive-negative
    assert excess>F(146,100)
    assert vol_bound<25
    assert excess/vol_bound>F(3,50)
    print("All thirty polar coordinates may move by 1/20. Positive-minus-negative")
    print("probe integral exceeds 1.46 and (-5,-2,0) dot the centroid exceeds 3/50.")
    data=json.loads((here/"orders.json").read_text())
    orders={''.join(map(str,(*leaf,*s,*t,*u,0)))
            for leaf in [(4,8,9),(8,4,9),(8,9,4)]
            for s,t,u in product([(3,7),(7,3)],[(2,6),(6,2)],[(1,5),(5,1)])}
    assert set(data)==orders and len(orders)==24
    for key,pts in data.items():
        assert len(pts)==10 and all(max(abs(u-v) for u,v in zip(p,q))<radius for p,q in zip(pts,xy))
        # These controls lie beyond the earlier 1/3000 root Gram row radius.
        assert pts[0]==[scale,0] and max(abs(p[0]-q[0]) for p,q in zip(pts,xy))*3000>scale
        normals=[[x,y,z//1000] for (x,y),z in zip(pts,heights)]
        assert all(z%1000==0 for z in heights)
        check(tree,normals)
        projections=[dot(normals[0],n) for n in normals]
        assert len(set(projections))==10
        assert ''.join(map(str,sorted(range(10),key=projections.__getitem__)))==key
    print("24 strict, full-rank, ten-exposed controls verified, one for every canonical order.")
    print("All ten capped source tests hold strictly for every control.")

if __name__=="__main__":
    main()
