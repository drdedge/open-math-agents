from pathlib import Path
from collections import Counter
from itertools import combinations
import sys,json
if not __debug__:raise RuntimeError('Run with assertions enabled.')
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from five_cone import prep,certify,sandwich,dot
from five_bounds import piece,volume
from all_patterns import patterns

def main():
    deleted=(7,13)
    controls={}
    c=prep(deleted,1024);controls[1024]=c
    ns,faces,adj,data,rays,iv,scale=c
    pts,W,M=sandwich.base.geom(ns,[dot(n,n) for n in ns]);vs=list(pts)
    masks=patterns(vs,faces)
    eligible=sorted(mask for mask in masks if mask.bit_count()==5)
    hulls=sandwich.Hulls(vs,faces,ns,W,M,maximum_removed=max(m.bit_count() for m in masks))
    hull_hits=set()
    for mask in sorted(masks,key=lambda m:(-m.bit_count(),m)):
        if mask.bit_count()<5:break
        related=[m for m in eligible if m&mask==m and m not in hull_hits]
        if not related:continue
        group=tuple(i for i in range(20) if mask>>i&1)
        if len(hulls.check(group))>=2:hull_hits.update(related)
    hulls.reset()
    rows=[]
    for mask in eligible:
        gr=tuple(i for i in range(20) if mask>>i&1)
        edges,tets,active=piece(faces,adj,gr)
        # A sum of all compatible rays realizes the strict sign chamber.
        raw=[r for r,(p,n) in rays.items() if not (p&~mask or n&mask)]
        form=tuple(map(sum,zip(*raw)))
        gaps=[dot(form,v) for v in iv]
        assert all(gaps) and all((g>0)==bool(mask>>i&1) for i,g in enumerate(gaps))
        cuts=[tuple(a+(b-a)*gaps[i]/(gaps[i]-gaps[j]) for a,b in zip(vs[i],vs[j])) for i,j in edges]
        local=[vs[i] for i in gr]+cuts
        keep={v:fs for i,(v,fs) in enumerate(pts.items()) if i not in gr}
        keep.update({v:(faces[i]&faces[j])|{12} for v,(i,j) in zip(cuts,edges)})
        apex=tuple(sum(axis)/len(keep) for axis in zip(*keep))
        weight=W;moment=[4*x for x in M]
        for indices in tets:
            tet=[local[i] for i in indices];w=abs(volume(*tet));assert w>0
            weight-=w;moment=[m-w*sum(axis) for m,axis in zip(moment,zip(*tet))]
        direct=0;md=[0]*3
        for f in range(13):
            poly=[v for v,fs in keep.items() if f in fs]
            assert len(poly)>=3
            center=tuple(sum(axis)/len(poly) for axis in zip(*poly))
            for a,b in combinations(poly,2):
                if len(keep[a]&keep[b])!=2:continue
                t=(apex,center,a,b);w=abs(volume(*t));direct+=w
                md=[m+w*sum(axis) for m,axis in zip(md,zip(*t))]
        assert (direct,md)==(weight,moment)
        result=[0,0,0]
        for stage,(grid,depth,budget,graph) in enumerate([(1024,12,1600,True),(65536,28,20000,True)],1):
            if grid not in controls:controls[grid]=prep(deleted,grid)
            ok,n,cells=certify(controls[grid],mask,depth,budget,graph)
            if ok:result=[stage,n,cells];break
        rows.append([mask,len(edges),int(mask in hull_hits),*result])
        print(json.dumps(rows[-1]),flush=True)
    ledger=D/'certificates.json'
    if '--generate' in sys.argv:
        ledger.write_text('[\n'+',\n'.join(json.dumps(r,separators=(',',':')) for r in rows)+'\n]\n')
    else:assert rows==json.loads(ledger.read_text())
    print(json.dumps(dict(deleted=deleted,masks=len(rows),crossing_edges=dict(Counter(r[1] for r in rows)),hull=len(hull_hits),cones=sum(r[3]>0 for r in rows),both=sum(r[2] and r[3]>0 for r in rows),combined=sum(bool(r[2] or r[3]) for r in rows))))
if __name__=='__main__':main()
