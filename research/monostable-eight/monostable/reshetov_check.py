"""Exact reconstruction of Reshetov's 14-face upper witness.

Based on the upper-witness verifier in Left to Solve PR 222294.
"""

from fractions import Fraction
from itertools import combinations


def require(test, message):
    if not test:
        raise ArithmeticError(message)


def dot(a,b):
    return sum(x*y for x,y in zip(a,b))


def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])


def det(a,b,c):
    return dot(a,cross(b,c))


def verify_upper():
    # Reshetov (2014), Appendix A. Support planes n.x = n.n.
    normals=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),
             (1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),
             (0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
    offsets=[dot(n,n) for n in normals]
    # A strictly positive dependency among four spanning normals bounds the body.
    bounded=False
    for four in combinations(normals,4):
        coefs=[(-1)**i*det(*(four[:i]+four[i+1:])) for i in range(4)]
        if min(coefs)>0 or max(coefs)<0:
            bounded=True
            break
    require(bounded, "unbounded half-spaces")
    active={}
    for ids in combinations(range(len(normals)),3):
        a,b,c=(normals[i] for i in ids)
        d=det(a,b,c)
        if not d:
            continue
        cof=(cross(b,c),cross(c,a),cross(a,b))
        v=tuple(Fraction(sum(offsets[h]*u[s] for h,u in zip(ids,cof)),d) for s in range(3))
        slack=[z-dot(n,v) for n,z in zip(normals,offsets)]
        if min(slack)>=0:
            active[v]={i for i,t in enumerate(slack) if t==0}
    require(len(active)==24 and all(len(f)==3 for f in active.values()), "unexpected vertices")
    total=0
    moment=[0,0,0]
    for i in range(len(normals)):
        face=[v for v in active if i in active[v]]
        require(len(face)>=3, "inactive face")
        center=tuple(sum(x)/len(face) for x in zip(*face))
        edges=[(v,u) for v,u in combinations(face,2) if len(active[v]&active[u])==2]
        require(len(edges)==len(face), "invalid edge count")
        for v,u in edges:
            volume6=abs(det(center,v,u))
            require(volume6>0,"degenerate face triangle")
            total+=volume6
            for k in range(3):
                moment[k]+=volume6*(center[k]+v[k]+u[k])
    centroid=[s/(4*total) for s in moment]
    stable=[]
    for i,(n,b) in enumerate(zip(normals,offsets)):
        foot=[x+(b-dot(n,centroid))*y/b for x,y in zip(centroid,n)]
        require(dot(foot,n)==b,"invalid projection")
        slack=[z-dot(m,foot) for j,(m,z) in enumerate(zip(normals,offsets)) if i!=j]
        require(min(slack)!=0,"foot on the boundary of a face")
        if min(slack)>0:
            stable.append(i)
    require(len(stable)==1, "wrong number of stable faces")
    return len(normals)


if __name__ == "__main__":
    print(verify_upper())
