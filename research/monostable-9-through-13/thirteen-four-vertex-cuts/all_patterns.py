"""Count all strict removal patterns that preserve thirteen facets, at every size."""
from collections import Counter,defaultdict
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import ALL,base,combinations,dot,plane_rays


def patterns(vertices,faces):
    # At a weakly compatible ray, any choice of signs at its zero vertices is
    # a possibility. Aggregate strict signs across rays to test each chamber.
    covered=defaultdict(int)
    facets=[sum(1<<i for i,f in enumerate(faces) if j in f) for j in range(12)]
    for pos,neg in plane_rays(vertices,removed_count=None).values():
        if any(pos & f == f for f in facets):
            continue
        zero=ALL^(pos|neg)
        subsets=[0]
        for i in range(20):
            if zero & (1<<i):
                subsets.extend([s | (1<<i) for s in subsets])
        strict=pos|neg
        for subset in subsets:
            cut=pos|subset
            if cut and all(cut & f != f for f in facets):
                covered[cut] |= strict
    return {mask for mask,strict in covered.items() if strict==ALL}


def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    totals=Counter()
    for deleted in combinations(range(14),2):
        ns=[a for i,a in enumerate(base.N) if i not in deleted]
        pts,_,_=base.geom(ns,[dot(a,a) for a in ns])
        masks=patterns(list(pts),list(pts.values()))
        result=Counter(mask.bit_count() for mask in masks)
        print(deleted,sorted(result.items()),flush=True)
        totals.update(result)
    assert [totals[k] for k in range(1,5)]==[1820,2730,4917,7289]
    print('all counts',sorted(totals.items()),'total',sum(totals.values()))


if __name__=='__main__':main()
