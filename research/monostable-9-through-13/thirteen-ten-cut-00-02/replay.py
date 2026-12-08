"""Verify all ten-vertex, thirteen-facet cuts on deletion (0,2)."""
from pathlib import Path
from unittest.mock import patch
from collections import Counter
import ast,json,sys
HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT/'thirteen-five-polarized-pilot'))
import five_cone
from five_cone import prep,sandwich,dot
from five_bounds import piece,volume
from all_patterns import patterns
sys.path.insert(0,str(ROOT/'thirteen-large-cuts-09-10'))
from cuts import verify_moments
sys.path.insert(0,str(HERE))
from direct import build,retained_fan

def verify_fan(points,faces,adj,group,signs,W,M):
    # The existing volume/moment check uses cap subtraction and a separate retained fan.
    verify_moments(points,faces,adj,group,signs,W,M)
    vs=list(points)
    edges,removed,_=piece(faces,adj,group)
    tips=[tuple(a+(b-a)*signs[i]/(signs[i]-signs[j]) for a,b in zip(vs[i],vs[j])) for i,j in edges]
    retained,direct=retained_fan(faces,adj,group,edges)
    weight=0;moment=[0,0,0]
    for vertices,tets in (([vs[i] for i in retained]+tips,direct),([vs[i] for i in group]+tips,removed)):
        for tet in tets:
            simplex=[vertices[i] for i in tet]
            w=abs(volume(*simplex))
            assert w>0
            weight+=w
            for k,coords in enumerate(zip(*simplex)):
                moment[k]+=w*sum(coords)
    assert weight==W and moment==[4*x for x in M]
    return len(edges)

def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    pair=(0,2)
    control=prep(pair,1024,removed_count=10)
    ns,faces,adj,_,rays,iv,_=control
    points,W,M=sandwich.base.geom(ns,[dot(n,n) for n in ns])
    masks=patterns(list(points),faces)
    assert max(m.bit_count() for m in masks)==10
    eligible=sorted(m for m in masks if m.bit_count()==10)
    hull=sandwich.Hulls(list(points),faces,ns,W,M,maximum_removed=10)
    results=[]
    with patch.object(five_cone,'build',build):
        for m in eligible:
            group=tuple(i for i in range(20) if m>>i&1)
            rr=[r for r,(pos,neg) in rays.items() if not(pos&~m or neg&m)]
            plane=tuple(map(sum,zip(*rr)))
            signs=[dot(plane,v) for v in iv]
            assert all(signs) and all((s>0)==bool(m>>i&1) for i,s in enumerate(signs))
            crossings=verify_fan(points,faces,adj,group,signs,W,M)
            if len(hull.check(group))>=2:
                stage,n,c=1,0,0
            else:
                ok,n,c=five_cone.certify(control,m,12,1600,True)
                assert ok,m
                stage=2
            results.append([m,crossings,stage,n,c])
    hull.reset()
    counts=Counter(r[2] for r in results)
    assert counts=={1:1,2:23}
    source=ROOT/'thirteen-four-vertex-cuts/ALL-SANDWICH.txt'
    prefix='(0, 2) '
    line,=[s[len(prefix):] for s in source.read_text().splitlines() if s.startswith(prefix)]
    historical_hits,historical_totals=(dict(ast.literal_eval(s)) for s in line.split(' of '))
    assert (counts[1],len(results))==(historical_hits[10],historical_totals[10])
    if '--generate' in sys.argv:
        (HERE/'ledger.json').write_text(json.dumps(results,separators=(',',':'))+'\n')
    else:assert json.loads((HERE/'ledger.json').read_text())==results
    print('Deletion (0,2): 24 ten-vertex chambers, 1 retained-hull and 23 direct/cap cone certificates.')
    print('Independent retained and removed moments match for all 24. Cone nodes',sum(r[3] for r in results),
          'from',sum(r[4] for r in results),'initial cells.')
    print('Uniform chamber and affine representative share mask 62138:',next(r for r in results if r[0]==62138))

if __name__=='__main__':main()
