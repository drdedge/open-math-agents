"""Uniform centroid bounds for arbitrary convex solids between nested hulls."""
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import base,det,dot,sub,plane_rays,pattern_planes


def cyclic(ids,vertices,n):
    # Extract the edges of the convex planar polygon by supporting-line signs.
    successor={}
    for a,b in combinations(ids,2):
        inward=base.cross(n,sub(vertices[b],vertices[a]))
        vals=[dot(inward,sub(vertices[c],vertices[a])) for c in ids if c not in (a,b)]
        if min(vals)>0:
            successor[a]=b
        elif max(vals)<0:
            successor[b]=a
    order=[min(ids)]
    while len(order)<len(ids):
        new=successor[order[-1]]
        assert new not in order
        order.append(new)
    assert successor[order[-1]]==order[0]
    return order


class Hulls:
    def __init__(self,vertices,faces,normals,weight,moment,maximum_removed=4):
        self.v=vertices
        self.ns=normals
        self.weight=weight
        self.moment=moment
        self.polygons=[cyclic([i for i,f in enumerate(faces) if j in f],vertices,n)
                       for j,n in enumerate(normals)]
        self.seen={i:[] for i in range(20)}
        for ray,(pos,neg) in plane_rays(vertices,removed_count=None).items():
            if 0 < pos.bit_count() <= maximum_removed:
                boundary=[i for i in range(20) if (pos|neg)&(1<<i)==0]
                if len(boundary)>3:
                    boundary=cyclic(boundary,vertices,ray[:3])
                for i in range(20):
                    if pos & (1<<i):
                        self.seen[i].append((pos,ray[:3],boundary))

    @lru_cache(maxsize=None)
    def shell_step(self,mask,i):
        cells=[]
        for pos,n,boundary in self.seen[i]:
            if pos & ~mask:
                continue
            ids=[j for j in boundary if mask & (1<<j)==0]
            if len(ids)<3:continue
            # A subset of vertices of a convex face inherits its cyclic order.
            order=ids
            for u,v in zip(order[1:],order[2:]):
                tet=tuple(sorted((i,order[0],u,v)))
                cells.append(tet)
        assert cells and len(set(cells))==len(cells)
        return cells

    @lru_cache(maxsize=None)
    def volume(self,tet):
        a,b,c,d=[self.v[i] for i in tet]
        w=abs(det(sub(b,a),sub(c,a),sub(d,a)))
        assert w>0
        return w

    @lru_cache(maxsize=None)
    def side(self,j,a,b):
        u=self.v[a]
        inward=base.cross(self.ns[j],sub(self.v[b],u))
        bias=dot(inward,u)
        return ([dot(inward,p)-bias for p in self.v],
                dot(inward,self.moment)-bias*self.weight)

    @lru_cache(maxsize=None)
    def upper(self,j,a,b,tet):
        values,_=self.side(j,a,b)
        v=sorted(values[i] for i in tet)
        if v[-1]<=0:return 0
        if v[0]>=0:return self.volume(tet)*sum(v)/4
        # Confluent divided difference of (x_+)^4 equals four times the
        # tetrahedron mean of max(L,0). Repetition uses the exact derivative.
        from math import comb
        y=[max(0,x)**4 for x in v]
        for degree in range(1,4):
            y=[(y[k+1]-y[k])/(v[k+degree]-v[k]) if v[k+degree]!=v[k]
               else comb(4,degree)*max(0,v[k])**(4-degree) for k in range(4-degree)]
        return self.volume(tet)*y[0]/4

    def check(self,removed):
        possible={}
        for j,poly in enumerate(self.polygons):
            retained=[i for i in poly if i not in removed]
            if len(retained)<3:continue
            edges=list(zip(retained,retained[1:]+retained[:1]))
            if all(self.side(j,a,b)[1]>0 for a,b in edges):
                possible[j]=edges
        if len(possible)<2:
            return []  # The verifier only needs certificates of two stable faces.
        mask=sum(1<<i for i in removed)
        cells=[]
        for i in removed:
            cells.extend(self.shell_step(mask,i))
            mask ^= 1<<i
        assert 0<sum(self.volume(t) for t in cells)<self.weight
        stable=[]
        for j,edges in possible.items():
            for a,b in edges:
                vals,m=self.side(j,a,b)
                if m<=0 or m<=sum(self.upper(j,a,b,t) for t in cells):
                    break
            else:stable.append(j)
        return stable

    def reset(self):
        for f in (self.shell_step,self.volume,self.side,self.upper):
            f.cache_clear()


def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    covered=total=0
    for deleted in combinations(range(14),2):
        ns=[a for i,a in enumerate(base.N) if i not in deleted]
        hs=[dot(a,a) for a in ns]
        pts,weight,moment=base.geom(ns,hs)
        vs,faces=list(pts),list(pts.values())
        adj=[{j for j in range(20) if i!=j and len(f&faces[j])==2} for i,f in enumerate(faces)]
        hulls=Hulls(vs,faces,ns,weight,moment)
        valid=[]
        for group,n,h in pattern_planes(vs,adj,faces):
            if group is None:break
            valid.append(len(hulls.check(group))>=2)
        print(deleted,'covered',sum(valid),'of',len(valid),flush=True)
        covered+=sum(valid)
        total+=len(valid)
        hulls.reset()
    assert (covered,total)==(5550,7289)
    print('all controls:',covered,'of',total,'four-vertex families')

if __name__=='__main__':main()
