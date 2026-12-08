"""Replay all 234 signed, two-parameter exclusions, stopping on any unproved family."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from itertools import combinations
from cover import run
from regions import RES,det
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O.')
    for d in [1,9,10]:
        n=RES[:d]+RES[d+1:]
        assert all(any(x for x in __import__('verify_near').cross(a,b)) for a,b in combinations(n,2))
        def positive_four(w):
            v=[(-1)**i*det(*(w[:i]+w[i+1:])) for i in range(4)]
            return min(v)>0 or max(v)<0
        assert any(positive_four(q) for q in combinations(n,4))
        for u,v in combinations(range(13),2):
            covered,split,left=run(d,u,v,5);assert covered and not left
