"""Exact partition of weak rooted trees of sizes two through nine."""
from fractions import Fraction as F
from pathlib import Path
from itertools import product
import importlib.util,json,lzma
here=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('rootonly',here/'check.py')
c=importlib.util.module_from_spec(spec);spec.loader.exec_module(c)
def explicit(p,z):
    a=[(F(x),F(y))for x,y in z['points']];w=list(map(F,z['weights']))
    assert len(a)==len(p)+1==len(w) and a[0]==(1,0) and w[0]==0
    assert all(0<=u<=F(10,27) for u in w)and sum(w)==1
    for i,k in enumerate(p,1):assert sum(a[i][t]*(a[k][t]-a[i][t])for t in (0,1))>=0
    for t in (0,1):assert sum(a[k][t]*u for k,u in enumerate(w))==(-F(1,3) if t==0 else 0)
def depth_witness(p):
    ds=c.depths(p);active=[i for i,d in enumerate(ds)if d>=5]
    if len(active)<3:return False
    levels=[(F(1),F(0))]
    for k in range(4):
        x,y=levels[-1];levels.append(((16*x-12*y)/25,(12*x+16*y)/25))
    levels.append((-F(1,3),F(0)))
    a=[levels[min(5,d)]for d in ds]
    w=[F(1,3) if i in active[:3]else F(0)for i in range(len(a))]
    explicit(p,{'points':a,'weights':w});return True
def smaller(n):
    reps={}
    for p in product(*(range(i)for i in range(1,n))):reps.setdefault(c.shape(p),p)
    return sorted(reps.values(),key=lambda p:(max(c.depths(p)),p))
def main():
    assert __debug__
    ts=c.catalog();excluded={c.shape(ts[i]) for i in c.verify_all()}
    known=json.loads(lzma.decompress((here/'witnesses.xz').read_bytes()))
    for n in range(9,1,-1):
        if n!=9:ts=smaller(n)
        need=set(range(len(ts)));no=set();yes=set();nxt=set()
        for i,p in enumerate(ts):
            if c.shape(p) in excluded:
                no.add(i)
                for k in range(1,n):
                    if k in p:continue
                    t=tuple(v-int(v>k) for j,v in enumerate(p,1)if j!=k)
                    nxt.add(c.shape(t))
            if depth_witness(p):yes.add(i)
            if str(i) in known.get(str(n),{}):
                explicit(p,known[str(n)][str(i)]);yes.add(i)
        assert not no&yes and no|yes==need
        print(n,'excluded',len(no),'feasible',len(yes),'of',len(ts))
        excluded=nxt
if __name__=='__main__':main()
