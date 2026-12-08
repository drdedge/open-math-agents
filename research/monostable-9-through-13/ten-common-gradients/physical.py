"""Integrate affine lower envelopes over exact facets and their angular sectors."""
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import runpy

HERE=Path(__file__).resolve().parent
lib=runpy.run_path(str(HERE.parent/'ten-edge-covariance/replay.py'))
dot,det,cross,sub=lib['dot'],lib['det'],lib['cross'],lib['minus']


def faces(normals):
    points={}
    for i,j,k in combinations(range(len(normals)),3):
        a,b,c=(normals[t] for t in (i,j,k))
        de=det(a,b,c)
        if not de:
            continue
        v=tuple(F(sum(q),de) for q in zip(cross(b,c),cross(c,a),cross(a,b)))
        vals=[1-dot(n,v) for n in normals]
        if min(vals)>=0:
            points[v]={s for s,t in enumerate(vals) if t==0}
    result=[]
    for i in range(len(normals)):
        vertices=[v for v,s in points.items() if i in s]
        loop=[vertices[0]]
        for _ in range(len(vertices)-1):
            loop.append(next(v for v in vertices if v not in loop and len(points[v]&points[loop[-1]])>=2))
        assert len(points[loop[0]]&points[loop[-1]])>=2
        result.append(loop)
    return result


def clip(poly,normal):
    answer=[]
    for a,b in zip(poly,poly[1:]+poly[:1]):
        x,y=dot(a,normal),dot(b,normal)
        if x>=0:
            answer.append(a)
        if x*y<0:
            answer.append(tuple((x*t-y*s)/(x-y) for s,t in zip(a,b)))
    return answer


def fan(poly):
    for i in range(1,len(poly)-1):
        a,b,c=poly[0],poly[i],poly[i+1]
        yield abs(det(a,b,c)), tuple((s+t+u)/3 for s,t,u in zip(a,b,c))


def test(normals):
    fs=faces(normals)
    n=len(fs)
    volume=sum(w for poly in fs for w,_ in fan(poly))
    h=[sum(w for w,_ in fan(poly))/volume for poly in fs]
    means=[tuple(sum(w*x[k] for w,x in fan(poly))/(volume*q) for k in range(3)) for poly,q in zip(fs,h)]
    assert all(sum(w*c[k] for w,c in zip(h,means))==0 for k in range(3))
    M=[[w*(1-dot(a,c)) for w,c in zip(h,means)] for a in normals]
    count=0
    for k in (2,3):
        for S in combinations(range(n),k):
            masses=[F(0)]*n
            probs={i:F(0) for i in S}
            for j,face in enumerate(fs):
                occupied=F(0)
                for i in S:
                    poly=face
                    for l in S:
                        if l!=i:
                            poly=clip(poly,sub(normals[i],normals[l]))
                    for w,x in fan(poly):
                        t=w/volume
                        occupied+=t; probs[i]+=t
                        masses[j]+=t*(1-dot(normals[i],x))
                assert occupied==h[j] and 0<=masses[j]<=min(M[i][j] for i in S)
            assert sum(probs.values())==1
            assert all(h[i]<=q<=F(37,64) for i,q in probs.items())
            assert sum(masses)>={2:F(1,3),3:F(1,9)}[k]
            assert all(3*sum(c*a[z] for c,a in zip(masses,normals))==
                       -sum(p*normals[i][z] for i,p in probs.items()) for z in range(3))
            count+=1
    return count


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    cube=[(1,0,0),(-1,0,0),(0,1,0),(0,-1,0),(0,0,1),(0,0,-1)]
    raw=cube+[(F(3,5),F(3,5),0),(-F(3,5),-F(3,5),0),
              (F(2,3),-F(2,3),0),(-F(2,3),F(2,3),0)]
    count=test(cube)+test(raw)
    print(f'Integrated {count} pair and triple gradient identities on two rational solids.')
