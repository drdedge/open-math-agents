from pathlib import Path
from itertools import combinations
from fractions import Fraction as F
from math import lcm
import gzip,json,sys
assert __debug__
here=Path(__file__).resolve().parent;research=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else here.parents[1]
sys.path[:0]=[str(research/'ten-142'),str(research/'ten-physical-roots/model')]
from order_check import rows
from primitives import sym
from verify import cert
def vertices(t):
    cap=F(31,100)*t+F(31,150)
    eligible=set(range(10))-{0,4}
    out=set()
    for n in range(len(eligible)+1):
        if n*cap>t:break
        for ks in combinations(eligible,n):
            u=[0]*10
            for i in ks:u[i]=cap
            out.add(tuple(u))
            if 0<t-n*cap<cap:
                for i in eligible-set(ks):
                    v=list(u);v[i]=t-n*cap;out.add(tuple(v))
    return sorted(out)
for f in sorted(here.glob('wallT-*.gz')):
    key=f.stem.split('-')[-1];o=tuple(map(int,key));sh=rows(o)
    for text,(w,records)in json.loads(gzip.decompress(f.read_bytes())).items():
        t=F(text);vs=vertices(t);assert len(vs)==len(records)
        for z,receipt in zip(vs,records):
            v=[-3*c-F(i in (0,4))for i,c in enumerate(z)]
            den=lcm(*(c.denominator for c in v))
            row=sym(dict(enumerate(w)),{i:int(c*den)for i,c in enumerate(v)})
            assert cert(sh+[tuple(-a for a in row)],receipt)
        print(key,'T >',t,'verified across',len(vs),'extreme wall-mass allocations')
