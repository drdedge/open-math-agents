"""Necessary blocker inequalities for all metrics on a contraction interval."""
from pathlib import Path
import sys
from fractions import Fraction as F
from functools import cache
from itertools import combinations
HERE=Path(__file__).resolve().parent
D=HERE.parent
if not (D/'thirteen-contraction-full-metric').is_dir():
    D=D/'monostable-checkpoint/research/monostable-9-through-13'
sys.path.insert(0,str(D/'thirteen-contraction-full-metric'))
import branches
from interval import boxes,irow,minus,plus,det,merge,P,bil
from affine import primitive
from itertools import product
from certify import Search
from math import lcm

def edge_neighbors(edge,a,b):
    """Include each pair incident to a possibly supporting triple."""
    fixed=tuple(p for i,p in enumerate(P) if i not in edge)
    def evaluations(at):
        verts=(*fixed,merge(edge,at))
        rows=[]
        for p in verts:
            rows.append([tuple(p[k]*q[3]-q[k]*p[3] for k in range(3)) for q in verts])
        ds={}
        for i,j,k,l in combinations(range(13),4):
            # triple affine differences have denominator h_i h_j h_k h_l^3
            ds[i,j,k,l]=F(det(rows[i][l],rows[j][l],rows[k][l]),
                            verts[i][3]*verts[j][3]*verts[k][3]*verts[l][3]**3)
        return ds
    ends=evaluations(a),evaluations(b)
    adj=[set() for _ in range(13)]
    for ids in combinations(range(13),3):
        for sign in (-1,1):
            low,high=F(0),F(1)
            for l in set(range(13))-set(ids):
                key=tuple(sorted((*ids,l)))
                orient=sign*(-1)**sum(i>l for i in ids)
                x,y=(orient*d[key] for d in ends)
                if x<0:
                    if y<0:break
                    low=max(low,-x/(y-x))
                elif y<0:high=min(high,x/(x-y))
                if low>high:break
            else:
                for i,j in combinations(ids,2):adj[i].add(j);adj[j].add(i)
                break
    return adj

def make(edge,a,b):
    adj=edge_neighbors(edge,a,b)
    obj=object.__new__(Search)
    obj.ids=list(range(13));obj.faces=[];obj.rows={};obj.dirs=[]
    obj.approx={};obj.nodes=0;obj.cache=[];obj.witness=None
    enclosures={}
    for k in range(4):
        x=a+(b-a)*k/4;y=a+(b-a)*(k+1)/4
        pts,_=boxes(edge,x,y)
        for i,nb in enumerate(adj):
            for j in nb:
                diff=[minus(u,v) for u,v in zip(pts[j],pts[i])]
                add=[plus(u,v) for u,v in zip(pts[j],pts[i])]
                for kind,row in [('b',irow(pts[i],diff)),('o',irow(add,diff))]:
                    key=f'{kind}{i}-{j}'
                    scale=max(abs(z) for lim in row for z in lim)
                    scaled=[(l/scale,h/scale) for l,h in row]
                    if key not in enclosures:enclosures[key]=scaled
                    else:enclosures[key]=[(min(l,p),max(h,q)) for (l,h),(p,q) in zip(enclosures[key],scaled)]
    G=1<<38
    for key,row in enclosures.items():
        mid=[int((u+v)*G/2) for u,v in row]
        err=[max(abs(G*u-m),abs(G*v-m)) for (u,v),m in zip(row,mid)]
        # |Qij| <= (Qii+Qjj)/2. Strict headroom handles equality blockers.
        for i,cross in enumerate(((4,5),(3,5),(3,4))):
            rho=err[i]+sum(err[k] for k in cross)/2
            mid[i]+=int(rho)+1
        obj.rows[key]=primitive(mid)
    for i,nb in enumerate(adj):
        obj.faces.append([f'b{i}-{j}' for j in sorted(nb)])
    for d in product(range(-1,2),repeat=3):
        if d>(0,0,0):
            key='d'+','.join(map(str,d))
            obj.dirs.append(key);obj.rows[key]=primitive(bil(d,d))
    return obj
