"""Reduce certificate size by rationally rounding nonzero dual multipliers."""
import gzip,json,math,sys
from pathlib import Path
from contextlib import redirect_stdout
from io import StringIO
from dual_check import verify
def round_weight(w,n):
    step=10**max(0,len(str(abs(w)))-n)
    return ((w+step//2)//step)*step
def compress(p):
    orig=json.loads(gzip.decompress(p.read_bytes()))
    if orig.get('digits'):return
    for precision in (5,7,9,12):
        new={**orig,'digits':precision,'terms':[]}
        for w,kind,i,*extra in orig['terms']:
            if kind==2:
                v=extra[0]
                # First reduce direction and update the weight for its normalized integer row.
                from math import gcd
                g=gcd(*(abs(a)for a in v)) or 1
                v=[a//g for a in v]
                scale=10**max(0,len(str(max(map(abs,v))))-precision)
                u=[(a+scale//2)//scale for a in v]
                if not any(u):continue
                # A primitive vector's symmetric-square monomial row has gcd one.
                gg=gcd(*(abs(a)for a in u)) or 1
                u=[a//gg for a in u]
                w*=scale**2*gg**2
                extra=[u]
            new['terms'].append([round_weight(w,precision),kind,i,*extra])
        try:
            with redirect_stdout(StringIO()):verify(new)
        except AssertionError:continue
        buf=gzip.compress(json.dumps(new,separators=(',',':')).encode(),mtime=0)
        if len(buf)<p.stat().st_size:
            old=p.stat().st_size
            q=p.with_suffix('.tmp');q.write_bytes(buf);q.replace(p)
            print(p.name,old,len(buf),precision,flush=True)
        return
if __name__=='__main__':
    for fn in sys.argv[1:]:compress(Path(fn))
