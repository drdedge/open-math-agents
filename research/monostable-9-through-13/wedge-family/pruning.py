"""Exclude positive affine thickness on every 8–11-vertex subset of the stated controls."""
from itertools import combinations
from math import comb
from pathlib import Path
import json,sys
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from locus import search
def main():
    top=[(-894,449),(-726,784),(-474,1016),(-169,1159),(178,1209),(557,1154),(956,961),(1336,583),(1590,0)]
    symmetric=top+[(x,-y) for x,y in reversed(top[:-1])]
    asymmetric=json.loads((ROOT/'spiral15.json').read_text())
    for name,q,reflect in [('19-face control',symmetric,True),('17-face control',asymmetric,False)]:
        if reflect:assert all(q[16-i]==(x,-y) for i,(x,y) in enumerate(q))
        for n in range(8,12):
            count=0
            for ix in combinations(range(len(q)),n):
                mirror=tuple(sorted(16-i for i in ix)) if reflect else ix
                if ix>mirror:continue
                assert search([q[i] for i in ix]) is None, (name,ix)
                count+=1+(ix!=mirror)
            assert count==comb(len(q),n)
            print(name,n,'selected vertices;',count,'all-density exclusions',flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions.')
    main()
