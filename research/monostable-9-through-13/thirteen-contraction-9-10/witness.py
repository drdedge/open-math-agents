"""Recover and replay a strict physical witness at an exact mixing parameter."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import F,P,merge,bil,det,primitive
from affine import dot,geom
import json
from decimal import Decimal,localcontext


def points_for(planes):
    normals=[p[:3] for p in planes];offsets=[p[3] for p in planes]
    normals,heights,_=geom(list(range(len(planes))),normals,offsets)
    return [tuple(F(u,h) for u in n) for n,h in zip(normals,heights)]


def planes_for(edge,t):
    assert 0<=t<=1
    return tuple(p for i,p in enumerate(P) if i not in edge)+(merge(edge,t),)


def matrix(q):
    return ((q[0],q[5],q[4]),(q[5],q[1],q[3]),(q[4],q[3],q[2]))


def check(points,q):
    m=matrix(q)
    assert q[0]>0 and q[0]*q[1]-q[5]**2>0 and det(*m)>0
    gaps=[max(dot(q,bil(p,[v-u for u,v in zip(p,other)])) for j,other in enumerate(points) if j!=i)
          for i,p in enumerate(points)]
    return gaps


def metric_from_polar_map(T):
    cols=list(zip(*T))
    return [dot(cols[i],cols[j]) for i,j in ((0,0),(1,1),(2,2),(1,2),(0,2),(0,1))]


def rational_map(points,q):
    # T acts on polar normals. Its inverse transpose acts on primal vertices.
    # Approximate a Cholesky factor, then verify the actual integer map.
    with localcontext() as ctx:
        ctx.prec=160
        m=matrix(q);L=[[Decimal(0)]*3 for _ in range(3)]
        for i in range(3):
            for j in range(i+1):
                z=Decimal(m[i][j])-sum(L[i][k]*L[j][k] for k in range(j))
                L[i][j]=z.sqrt() if i==j else z/L[j][j]
        for p in (20,35,60,90,120,200):
            T=[[int(x*2**p) for x in col] for col in zip(*L)]
            if not det(*T):continue
            g=metric_from_polar_map(T)
            v=check(points,g)
            if min(v)<0<sorted(v)[1]:return T,g,v
    return None


def replay(path):
    doc=json.loads(path.read_text());edge=tuple(doc['edge']);t=F(doc['t'])
    from intervals import original_edges
    assert edge in original_edges()
    T=doc['polar_map']
    assert len(T)==3 and all(len(row)==3 and all(type(v)==int for v in row) for row in T) and det(*T)
    q=metric_from_polar_map(T);assert q==doc['metric']
    gaps=check(points_for(planes_for(edge,t)),q)
    assert min(gaps)<0 and sorted(gaps)[1]>0 and gaps.index(min(gaps))==doc['stable']
    return doc['stable']


def recover(edge,t,record,out):
    import numpy as np
    from scipy.optimize import linprog
    pts=points_for(planes_for(edge,t))
    scaled=[(10*p[0],p[1],p[2]) for p in pts]
    rows={(i,j):np.array([float(v) for v in bil(p,[b-a for a,b in zip(p,q)])])
          for i,p in enumerate(scaled) for j,q in enumerate(scaled) if i!=j}
    def accept(q):
        for denominator in (10**7,10**10,10**14,10**17):
            g=primitive([F(round(float(z)*denominator)*f,denominator)
                         for z,f in zip(q,(100,1,1,1,10,10))])
            m=matrix(g)
            if g[0]<=0 or g[0]*g[1]<=g[5]**2 or det(*m)<=0:continue
            vals=check(pts,g)
            if sorted(vals)[0]<0<sorted(vals)[1]:
                path=out/f'witness-{t.numerator}-{t.denominator}.json'
                result=rational_map(pts,g)
                if result is None:continue
                T,g,vals=result
                data={'edge':list(edge),'t':str(t),'polar_map':T,'metric':g,'stable':vals.index(min(vals))}
                path.write_text(json.dumps(data,indent=2)+'\n')
                print('verified physical witness',path,replay(path),flush=True);return True
        return False
    q=np.array(record['q'])
    if accept(q):return True
    chosen=[tuple(map(int,k[1:].split('-'))) for k in record['keys']]
    root=(set(range(13))-{i for i,j in chosen}).pop()
    by_score=[(i,max((j for j in range(13) if j!=i),key=lambda j:rows[i,j]@q)) for i in range(13)]
    for blockers in (chosen,[(i,j) for i,j in by_score if i!=root]):
        R=[rows[k]/np.linalg.norm(rows[k]) for k in blockers]
        R.extend(np.eye(6)[:3])
        for _ in range(64):
            inequalities=np.column_stack([-np.array(R),np.ones(len(R))])
            lp=linprog([0]*6+[-1],A_ub=inequalities,b_ub=np.zeros(len(R)),A_eq=[[1,1,1,0,0,0,0]],b_eq=[1],
                       bounds=[(-1,1)]*6+[(None,1)],method='highs')
            if not lp.success or lp.x[-1]<=0:break
            q=lp.x[:6]
            if accept(q):return True
            ev,vec=np.linalg.eigh(matrix(q))
            if ev[0]>0:break
            d=vec[:,0]
            R.append(np.asarray(bil(d,d)))
    return False

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    if len(sys.argv)>1:print(replay(Path(sys.argv[1])))
    else:
        pts=points_for(P)
        T,g,v=rational_map(pts,[1,1,1,0,0,0])
        assert det(*T) and g==metric_from_polar_map(T)
        assert min(v)<0<sorted(v)[1]
        print('14-face Reshetov Euclidean positive control, exact stable index',v.index(min(v)))
