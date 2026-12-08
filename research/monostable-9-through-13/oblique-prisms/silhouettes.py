"""Exhaustively classify all transverse prism parameters for each listed projection."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
import math
import sys
from pathlib import Path

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from directions import dot, hull, polar, witness
sys.path.insert(0,str(HERE.parent/'thirteen-construction'))
from exact import N, cross, det

def vertices(normals):
    offsets=[dot(row,row) for row in normals]
    points=set()
    for i,j,k in combinations(range(len(normals)),3):
        a,b,c=(normals[t] for t in (i,j,k))
        d=det(a,b,c)
        if d:
            cof=(cross(b,c),cross(c,a),cross(a,b))
            p=tuple(F(sum(z*offsets[t] for z,t in zip(xs,(i,j,k))),d) for xs in zip(*cof))
            if all(dot(n,p)<=v for n,v in zip(normals,offsets)):
                points.add(p)
    return sorted(points)

def projections(bound):
    # Orthonormal frames up to a common scale from nonzero integer quaternions.
    directions={}
    for w,x,y,z in product(range(-bound,bound+1),repeat=4):
        if math.gcd(w,x,y,z)!=1:
            continue
        a=(w*w+x*x-y*y-z*z,2*(x*y-w*z),2*(x*z+w*y))
        b=(2*(x*y+w*z),w*w-x*x+y*y-z*z,2*(y*z-w*x))
        n=cross(a,b)
        g=math.gcd(*n)
        if next(v for v in n if v)<0:
            g=-g
        normal=tuple(v//g for v in n)
        assert dot(a,b)==0 and dot(a,a)==dot(b,b)>0
        directions.setdefault(normal,(a,b))
    return directions

def main():
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    from json import loads
    import argparse
    parser=argparse.ArgumentParser()
    parser.add_argument('--bound',type=int,default=2)
    args=parser.parse_args()
    paired=loads((HERE.parent/'thirteen-facet-collapse/paired_control.json').read_text())
    rows=paired['feet']; k=paired['drop']
    for name,ns in [('Reshetov',N),('paired parent',rows),('paired deletion',rows[:k]+rows[k+1:])]:
        vs=vertices(ns)
        stats=Counter()
        for n,(a,b) in projections(args.bound).items():
            base=hull([(dot(a,p),dot(b,p)) for p in vs])
            p=polar(base)
            result=witness(p)
            if result is not None:
                raise RuntimeError(f'Monostable prism for {name}, direction {n}, polar rows {result}')
            stats[len(p)+2]+=1
        print(name, sum(stats.values()),'directions; prism families by facet count',dict(sorted(stats.items())),flush=True)

if __name__=='__main__':
    main()
