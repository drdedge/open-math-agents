from pathlib import Path
import sys,json,gzip
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'ten-395-tilted-orders'))
import replay as r
from cov import search
from fractions import Fraction as F
def model(o):
    n,E,R,G,cs=r.tilted_model(list(map(int,o)),[0])
    cs=[(d,s)for d,s in cs if d==11]
    for d,s in cs:
        w=s[0];z=s[r.col(0,7)]
        for a,b,k in [(7,-1,F(1,6)),(6,1,F(3,25)),(7,1,F(3,20)),(3,-1,F(2,35))]:
            item=z if (a,b)==(7,-1) else s[55+a]
            R.append(r.raw((b,item),(-k,w)))
        R.append(r.raw((1,s[r.col(7,7)]),(-F(37,100)**2,w)))
        R.append(r.raw((-1,s[r.col(7,7)]),(F(13,20)**2,w)))
    return n,E,R,G,cs
if __name__=='__main__':
 for o in sys.argv[1:]:
    m=model(o);print(o,len(m[2]),flush=True)
    v=search(m);print(bool(v),flush=True)
    if v:Path('/tmp/w395-'+o+'.gz').write_bytes(gzip.compress(json.dumps(v).encode()))
