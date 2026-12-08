"""Verify the listed complete interval certificates for one contraction."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import make,F
from branches import verify
from intervals import original_edges
import json,lzma


def check(edge,a,b,path):
    assert edge in original_edges() and 0<=a<b<=1
    roots=json.loads(lzma.decompress(path.read_bytes()))
    assert set(roots)=={str(i) for i in range(13)}
    obj=make(edge,a,b);circuits=set()
    # Cross-check the neighbor superset with an exact, independent midpoint hull.
    from witness import planes_for
    from affine import geom
    planes=planes_for(edge,(a+b)/2)
    _,_,mid_adj=geom(list(range(13)),[p[:3] for p in planes],[p[3] for p in planes])
    for i,neighbors in enumerate(mid_adj):
        assert all(f'b{i}-{j}' in obj.faces[i] for j in neighbors)
    for r,tree in roots.items():verify(obj,int(r),tree,circuits)
    return len(circuits)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    folder=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent
    manifest=json.loads((folder/'manifest.json').read_text())
    edge=tuple(manifest['edge'])
    total=0;last=F(manifest['span'][0])
    for row in manifest['intervals']:
        a,b=map(F,row[:2]);assert a==last
        path=folder/f'cover-{a.numerator}-{a.denominator}-{b.numerator}-{b.denominator}.xz'
        n=check(edge,a,b,path);assert n==row[2]
        print(f'[{a},{b}] 13 roots, {n} distinct circuit supports',flush=True)
        total+=n;last=b
    assert last==F(manifest['span'][1])
    print(f'Edge {edge}, span {manifest["span"]}, {len(manifest["intervals"])*13} interval/root cases, {total} interval-specific circuit supports.')
