"""Check a pair of copies of one homogeneous facet-moment cone."""
from dual_check import accumulate
from residual import upper
import gzip,json,sys
from pathlib import Path
def verify_clone(data):
    a,r=accumulate({**data,'terms':data['left']});b,s=accumulate({**data,'terms':data['right']})
    assert a==b
    # The first copy is alpha=4 H_selected/3 times the physical variables.
    # The second copy is (1-alpha) times the same variables.
    k=a.index((data['selector'],0,0))
    ms=data['equal'];assert len(ms)==45 and all(type(v)is int for v in ms)
    for t,v in enumerate(ms):
        r[t]+=3*v;r[45*k+t]-=4*v;s[45*k+t]-=4*v
    gaps=[-upper(r,a),-upper(s,a)]
    assert min(gaps)>0
    print('checked clone',data['tree'],data['j'],data['selector'],data['name'],len(data['left'])+len(data['right']),'gap',min(gaps))
if __name__=='__main__':
    for fn in sys.argv[1:]:verify_clone(json.loads(gzip.decompress(Path(fn).read_bytes())))
