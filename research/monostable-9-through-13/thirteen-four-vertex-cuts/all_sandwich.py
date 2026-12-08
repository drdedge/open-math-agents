"""Test all removal sizes, reusing inclusions between retained vertex hulls."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from all_patterns import patterns
from sandwich import Hulls,base,dot


def classify(deleted):
    ns=[n for i,n in enumerate(base.N) if i not in deleted]
    pts,w,m=base.geom(ns,[dot(n,n) for n in ns])
    vs,fs=list(pts),list(pts.values())
    masks=patterns(vs,fs)
    hulls=Hulls(vs,fs,ns,w,m,maximum_removed=max(s.bit_count() for s in masks))
    hits=set()
    for mask in sorted(masks,key=lambda s:(-s.bit_count(),s)):
        if mask in hits: continue
        group=tuple(i for i in range(20) if mask & (1<<i))
        if len(hulls.check(group))<2:continue
        # Retaining additional original vertices enlarges the inner hull.
        # The same pair of stable faces remains certified for all subsets.
        subset=mask
        while subset:
            hits.add(subset)
            subset=(subset-1)&mask
    known=Counter(s.bit_count() for s in hits&masks)
    eligible=Counter(s.bit_count() for s in masks)
    hulls.reset()
    return known,eligible


def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    verified,total=Counter(),Counter()
    pairs=list(combinations(range(14),2))
    if '--parallel' in sys.argv:
        from concurrent.futures import ProcessPoolExecutor
        pool=ProcessPoolExecutor(max_workers=3)
        rows=pool.map(classify,pairs)
    else:
        rows=map(classify,pairs)
    for deleted,(known,eligible) in zip(pairs,rows):
        print(deleted,sorted(known.items()),'of',sorted(eligible.items()),flush=True)
        verified.update(known)
        total.update(eligible)
    assert sum(verified.values())==26137 and sum(total.values())==55979
    print('covered',sorted(verified.items()),'of',sorted(total.items()))
    print('total',sum(verified.values()),'of',sum(total.values()))


if __name__=='__main__':main()
