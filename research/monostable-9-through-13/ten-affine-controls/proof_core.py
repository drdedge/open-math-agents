"""Exact integration, facet geometry and affine-metric certificate arithmetic."""
import itertools,math
from fractions import Fraction as F
from functools import reduce

def dot(x,y): return sum(a*b for a,b in zip(x,y))

def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])

def det(a,b,c): return dot(a,cross(b,c))

def geom(ids, normals, offsets):
    ns = [normals[i] for i in ids]
    bs = [dot(n,n) for n in ns] if offsets is None else [offsets[i] for i in ids]
    # An unbounded full-dimensional intersection has an extreme recession ray
    # crossing two independent input planes (the normals span 3-space here).
    assert any(det(*t) for t in itertools.combinations(ns,3))
    for n,m in itertools.combinations(ns,2):
        d=cross(n,m)
        if any(d):
            signs=[dot(k,d) for k in ns]
            if min(signs)>=0 or max(signs)<=0: return None
    verts={}
    for i,j,k in itertools.combinations(range(len(ns)),3):
        a,b,c=ns[i],ns[j],ns[k]
        den=det(a,b,c)
        if den==0: continue
        num=tuple(sum(h*t for h,t in zip((bs[i],bs[j],bs[k]),col)) for col in zip(cross(b,c),cross(c,a),cross(a,b)))
        if den<0: den=-den; num=tuple(-x for x in num)
        sl=[den*h-dot(num,n) for h,n in zip(bs,ns)]
        if min(sl)>=0: verts[tuple(F(s,den) for s in num)]={l for l,t in enumerate(sl) if t==0}
    mass=0
    m=[0,0,0]
    adj=[set() for n in ns]
    for i in range(len(ns)):
        vs=[v for v,ac in verts.items() if i in ac]
        assert len(vs)>=3
        mid=tuple(sum(col)/len(vs) for col in zip(*vs))
        edge_count=0
        for v,w in itertools.combinations(vs,2):
            js=(verts[v]&verts[w])-{i}
            if not js: continue
            assert len(js)==1
            adj[i].update(js)
            edge_count+=1
            vol=abs(det(v,w,mid))
            assert vol>0
            mass+=vol
            for q in range(3): m[q]+=vol*(v[q]+w[q]+mid[q])
        assert edge_count==len(vs)
    cs=[x/(4*mass) for x in m]
    hs=[b-dot(n,cs) for b,n in zip(bs,ns)]
    assert min(hs)>0
    return ns,hs,adj

def bil(a,b):
    return [a[0]*b[0],a[1]*b[1],a[2]*b[2],a[1]*b[2]+a[2]*b[1],a[0]*b[2]+a[2]*b[0],a[0]*b[1]+a[1]*b[0]]

def primitive(row):
    den=math.lcm(*(F(x).denominator for x in row))
    nums=[int(x*den) for x in row]
    g=reduce(math.gcd,nums,0)
    return [n//g for n in nums] if g else nums

def rows_for(ids, geometry=None):
    ns,hs,adj=geometry
    rows={}
    faces=[]
    for i,n in enumerate(ns):
        face=[]
        for j in sorted(adj[i]):
            key=f'b{i}-{j}'
            rows[key]=primitive(bil(n,[hs[i]*v-hs[j]*u for u,v in zip(n,ns[j])]))
            rows['o'+key[1:]]=primitive([v*hs[i]**2-u*hs[j]**2 for u,v in zip(bil(n,n),bil(ns[j],ns[j]))])
            face.append(key)
        faces.append(face)
    dirs=[]
    for d in itertools.product(range(-1,2),repeat=3):
        if not any(d) or next(v for v in d if v)<0: continue
        key='d'+','.join(map(str,d))
        rows[key]=primitive(bil(d,d))
        dirs.append(key)
    return rows,faces,dirs

def det_int(arr):
    a=[list(r) for r in arr]
    s=1; prev=1; n=len(a)
    for k in range(n-1):
        if not a[k][k]:
            p=next((j for j in range(k+1,n) if a[j][k]),None)
            if p is None: return 0
            a[k],a[p]=a[p],a[k]; s=-s
        v=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j]=(v*a[i][j]-a[i][k]*a[k][j])//prev
        prev=v
    return s*a[-1][-1] if n else 1

def impossible(rows):
    # If cofactors all have one sign and annihilate every coordinate,
    # the corresponding strict inequalities have a positive linear dependence.
    m=len(rows)
    if m<1 or m>7: return False
    for cols in itertools.combinations(range(6),m-1):
        sub=[[r[k] for k in cols] for r in rows]
        coeff=[(-1)**i*det_int(sub[:i]+sub[i+1:]) for i in range(m)]
        if not any(coeff): continue
        return (min(coeff)>=0 or max(coeff)<=0) and all(dot(coeff,col)==0 for col in zip(*rows))
    return False

def verify(data,geometry=None):
    ids=data['ids'];rows,faces,dirs=rows_for(ids,geometry)
    checked=set()
    def rec(root,used,node):
        if isinstance(node,list):
            rr=[]
            for k in node:
                if k.startswith('d'):
                    d=tuple(map(int,k[1:].split(',')));assert len(d)==3 and any(d)
                    rr.append(primitive(bil(d,d)))
                else:
                    assert ('b'+k[1:]) in used and k[0] in 'bo';rr.append(rows[k])
            sig=tuple(sorted(node))
            if sig not in checked:
                assert impossible(rr)
                checked.add(sig)
        elif 'cycle' in node:
            cyc=node['cycle']
            assert len(cyc)>=2 and len(set(cyc))==len(cyc)
            assert all(f'b{i}-{j}' in used for i,j in zip(cyc,cyc[1:]+cyc[:1]))
        else:
            i=node['face']
            assert i!=root and 0<=i<len(ids) and len(node['children'])==len(faces[i])
            for k,c in zip(faces[i],node['children']): rec(root,used|{k},c)
    for key,tree in data['roots'].items():rec(int(key),set(),tree)
    return set(map(int,data['roots']))

def balanced(points):
    a,b,c=max(itertools.combinations(points,3),key=lambda t:abs(det(*t)))
    D=det(a,b,c);sgn=1 if D>0 else -1
    ns=[tuple(sgn*z for z in (det(p,b,c),det(a,p,c),det(a,b,p))) for p in points]
    return geom(range(len(points)),ns,[abs(D)]*len(points))
