"""Exact elimination of both transverse prism parameters and the planar direction."""
from fractions import Fraction as F
from math import gcd, isqrt, lcm

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def cross(a,b):
    return a[0]*b[1]-a[1]*b[0]

def minus(a,b):
    return tuple(x-y for x,y in zip(a,b))

def hull(points):
    pts=sorted(set(map(tuple,points)))
    def chain(points):
        stack=[]
        for p in points:
            while len(stack)>=2 and cross(minus(stack[-1],stack[-2]),minus(p,stack[-1]))<=0:
                stack.pop()
            stack.append(p)
        return stack
    return chain(pts)[:-1]+chain(reversed(pts))[:-1]

def polar(points):
    v=hull(points)
    pairs=list(zip(v,v[1:]+v[:1]))
    area2=sum(cross(a,b) for a,b in pairs)
    assert area2>0
    c=[F(sum((a[i]+b[i])*cross(a,b) for a,b in pairs),3*area2) for i in range(2)]
    normals=[]
    for a,b in pairs:
        d=minus(b,a)
        n=(d[1],-d[0])
        h=dot(n,minus(a,c))
        assert h>0
        normals.append(tuple(F(x,h) for x in n))
    return normals

def polynomial_roots(coeff):
    c,b,a=coeff
    denominator=lcm(*(F(x).denominator for x in coeff))
    a,b,c=(int(x*denominator) for x in (a,b,c))
    if a==0:
        return [F(-c,b)] if b else []
    factor=gcd(gcd(abs(a),abs(b)),abs(c))
    if a<0:
        factor=-factor
    a,b,c=(v//factor for v in (a,b,c))
    disc=b*b-4*a*c
    if disc<0:
        return []
    q=isqrt(disc)
    if q*q==disc:
        return [F(-b+s*q,2*a) for s in (-1,1)]
    # A primitive irreducible quadratic with positive leading coefficient
    # and a root sign uniquely identify this irrational real number.
    return [(a,b,c,s) for s in (-1,1)]

def enclosure(root, bits):
    if isinstance(root,F):
        return root,root
    a,b,c,s=root
    scale=1<<bits
    lo=isqrt((b*b-4*a*c)*scale*scale)
    p=(-b*scale+s*lo,-b*scale+s*(lo+1))
    den=2*a*scale
    return F(min(p),den),F(max(p),den)

def samples(left,right,polys):
    roots={left,right}
    for poly in polys:
        roots.update(polynomial_roots(poly))
    bits=8
    while True:
        boxes=sorted((enclosure(root,bits),i,root) for i,root in enumerate(roots))
        if all(a[0][1]<b[0][0] for a,b in zip(boxes,boxes[1:])):
            break
        bits*=2
    inside=False
    for ((_,hi),_,a),((lo,_),_,_) in zip(boxes,boxes[1:]):
        if a==left:
            inside=True
        if a==right:
            break
        if inside:
            yield (lo+hi)/2

def value(f,t):
    return f[0]+f[1]*t+f[2]*t*t

def maximum(f,l,r):
    candidates=[value(f,l),value(f,r)]
    if f[2]<0:
        v=-f[1]/(2*f[2])
        if l<v<r:
            candidates.append(value(f,v))
    return max(candidates)

def witness(normals):
    lengths=[dot(p,p) for p in normals]
    root=max(range(len(normals)),key=lengths.__getitem__)
    if lengths.count(lengths[root])>1:
        return None
    pending=[i for i,p in enumerate(normals) if i!=root and
             all(dot(p,q)<=lengths[i] for q in normals)]
    for flip in (False,True):
        points=[(y,x) if flip else (x,y) for x,y in normals]
        def direction(t):
            return (t,F(1)) if flip else (F(1),t)
        breaks={F(-1),F(1)}
        def cut(p):
            if p[1] and -1 < -p[0]/p[1] < 1:
                breaks.add(F(-p[0],p[1]))
        for i,p in enumerate(points):
            cut(minus(p,points[i-1]))  # support vertex can change at an edge normal
        for i in pending:
            cut(points[i])
        def supports(t):
            projections=[x+y*t for x,y in points]
            low=min(range(len(points)),key=projections.__getitem__)
            high=max(range(len(points)),key=projections.__getitem__)
            return points[high],tuple(-u for u in points[low])
        first=sorted(breaks)
        for left,right in zip(first,first[1:]):
            a,b=supports((left+right)/2)
            cut(minus(a,b))
        bounds=sorted(breaks)
        for left,right in zip(bounds,bounds[1:]):
            mid=(left+right)/2
            a,b=supports(mid)
            q=min((a,b),key=lambda x:x[0]+mid*x[1])
            polys=[]
            for i in pending:
                p=points[i]
                s=1 if p[0]+mid*p[1]>=0 else -1
                polys.append((s*q[0]*p[0]-lengths[i],s*(q[0]*p[1]+q[1]*p[0]),
                              s*q[1]*p[1]-lengths[i]))
            if any(maximum(f,left,right)<=0 for f in polys):
                continue
            for t in samples(left,right,polys):
                if all(value(f,t)>0 for f in polys):
                    d=direction(t)
                    z=[dot(d,p) for p in normals]
                    lower=max((lengths[i]/abs(z[i]) for i in pending),default=F(0))
                    upper=min(max(z),-min(z))/dot(d,d)
                    assert lower<upper
                    k=(lower+upper)/2
                    u=tuple(k*x for x in d)
                    diff=k*min(max(z),-min(z))-dot(u,u)
                    v=min(F(1),diff/2)
                    assert 0<v*v<diff
                    rows=[(*p,0) for p in normals]+[(*u,v),(-u[0],-u[1],-v)]
                    gaps=[max(dot(p,q)-dot(p,p) for j,q in enumerate(rows) if i!=j)
                          for i,p in enumerate(rows)]
                    assert all(gaps) and [i for i,z in enumerate(gaps) if z<0]==[root]
                    return rows
    return None
