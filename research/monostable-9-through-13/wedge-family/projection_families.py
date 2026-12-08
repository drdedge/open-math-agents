"""Replay every affine density for each listed fixed projection."""
import json
import sys
from collections import Counter
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from locus import search
sys.path.insert(0,str(ROOT.parent/'oblique-prisms'))
from silhouettes import projections,vertices,hull,N
def dot3(a,b):return sum(x*y for x,y in zip(a,b))
def main():
    controls=json.loads((ROOT.parent/'thirteen-facet-collapse'/'paired_control.json').read_text())
    normals=controls['feet'];drop=controls['drop'];frames=projections(3)
    assert len(frames)==195
    for name,rows in [('Reshetov',N),('paired parent',normals),('paired deletion',normals[:drop]+normals[drop+1:])]:
        pts=vertices(rows);counts=Counter()
        for a,b in frames.values():
            q=hull([(dot3(a,v),dot3(b,v)) for v in pts])
            assert search(q) is None
            counts[len(q)+2]+=1
        print(name,len(frames),'all-density exclusions:',sorted(counts.items()),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
