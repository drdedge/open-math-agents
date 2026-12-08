"""All six-vertex cuts of the twelve-facet polyhedron with planes 9 and 10 deleted."""
from collections import Counter
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'thirteen-five-polarized-pilot'))
from five_cone import prep, certify, dot, sandwich
from all_patterns import patterns


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    pair = (9,10)
    rough = prep(pair,1024,6)
    normals, faces, _, _, rays, vertices, _ = rough
    points, _, _ = sandwich.base.geom(normals,[dot(n,n) for n in normals])
    masks = sorted(m for m in patterns(list(points),faces) if m.bit_count() == 6)
    assert len(masks) == 110
    results = []
    fine = None
    for mask in masks:
        generators = [a for a,(pos,neg) in rays.items() if not (pos & ~mask or neg & mask)]
        plane = tuple(map(sum,zip(*generators)))
        signs = [dot(plane,v) for v in vertices]
        assert all(signs) and all(bool(mask >> i & 1) == (s>0) for i,s in enumerate(signs))
        ok, nodes, cells = certify(rough,mask,12,1600,True)
        stage = 1 if ok else 0
        if not ok:
            if fine is None:
                fine = prep(pair,65536,6)
            ok,nodes,cells = certify(fine,mask,28,20000,True)
            stage = 2 if ok else 0
        results.append([mask,stage,nodes,cells])
    ledger = HERE/'six-cut-chambers.json'
    if '--generate' in sys.argv:
        ledger.write_text(json.dumps(results,separators=(',',':'))+'\n')
    else:
        assert results == json.loads(ledger.read_text())
    print('Deletion (9,10), six removed vertices:', dict(sorted(Counter(r[1] for r in results).items())))
    selected = sum(1<<i for i in (1,4,5,10,13,19))
    row, = [r for r in results if r[0] == selected]
    assert row[1:] == [1,1,1]
    print('Near-bistable sample chamber certified on its complete initial simplex.')


if __name__ == '__main__':
    main()
