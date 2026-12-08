"""Capped barycentric lift on ranked prefixes not yet excluded by a Gram certificate."""
from pathlib import Path
from rank import rows,forms,verify,unit
from verify_cap import pairs,equalities,definite,D
from itertools import permutations
import json,gzip,sys
def checklift(fs,z):
    B,eq=equalities(z['labels']);ms=[]
    assert z['omit'] is True and all(0<=h<10 for h in z['labels'])
    assert len(z['weights'])==B and len(z['equal'])==len(eq)
    for w in z['weights']:
        assert len(w)==len(fs) and all(type(v)==int and v>=0 for v in w)
        nz=[(v,f)for v,f in zip(w,fs) if v]
        ms.append([-2*sum(v*f[t] for v,f in nz)for t in range(D)])
    for w,e in zip(z['equal'],eq):
        assert type(w)==int
        for j,c in e.items():
            b,t=divmod(j,D);ms[b][t]-=w*c*(1+(pairs[t][0]==pairs[t][1]))
    return all(definite(m) for m in ms)
def run(ix,h,check):
    use_arc=str(h)[0] if str(h)[0] in "am" else ""
    labels=[int(i) for i in str(h).lstrip("am")]
    root=Path(__file__).resolve().parents[1];tree=tuple(json.loads((root/'ten-centroid/targets.json').read_bytes())[ix])
    generic=json.loads(gzip.decompress(Path(f'georank-{ix}-1000000000.gz').read_bytes()))
    p=Path(f'lift-{ix}-{h}.gz'); data=json.loads(gzip.decompress(p.read_bytes()))if p.exists()else{}
    from geometry import geometry
    base=forms(tree,-1)
    def make(order,arc=False):
        fs=base+geometry(tree)+rows(tree,[((1,)+(0,)*9,order)])[len(base):]
        if arc:
            sys.path.append(str(root/"nine-278-triples/j7"))
            from arc import rows as arc_rows
            from verify_cap import sym
            for terms in arc_rows(tree,order[0]):
                components=[(v,sym(unit[i],unit[j])) for v,i,j in terms]
                fs.append([sum(v*f[k] for v,f in components) for k in range(D)])
            from arc_hull import rows as hull_rows
            fs.extend(hull_rows(tree,order[0]))
            if arc=="m" and len(order)>=3:
                from multi_arc import rows as conditional_hull
                fs.extend(conditional_hull(tree,order[:3]))
        return fs
    def saved(z,order):
        return any(''.join(map(str,order[:k])) in z for k in range(1,len(order)+1))
    other={}
    for src in sorted(Path(".").glob(f"lift-{ix}-*.gz")):
        if src==p:continue
        oth=json.loads(gzip.decompress(src.read_bytes()))
        if check:
            for k,z in oth.items():assert checklift(make(tuple(map(int,k)),src.name.split("-")[-1][0] if src.name.split("-")[-1][0] in "am" else ""),z)
        other.update(oth)
    remaining=[o for o in permutations(range(10),4) if not saved(generic,o) and not saved(other,o)]
    if check:
        for key,z in generic.items(): assert verify(make(tuple(map(int,key))),z)
    if not check:
        from search import solve
        import numpy as np
    tested=set()
    for d in range(1,5):
        for o in remaining:
            pre=o[:d];k=''.join(map(str,pre))
            if saved(data,pre)or pre in tested:continue
            tested.add(pre)
            fs=make(pre,use_arc)
            if check:continue
            cut=[]
            for f in fs[len(base):]:
                m=np.zeros((10,10),dtype=int)
                for (a,b),v in zip(pairs,f):m[a,b]=m[b,a]=v
                cut.append(m)
            z=solve(tree,-1,labels,True,cut)
            if isinstance(z,dict) and checklift(fs,z):
                data[k]=z;p.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
                print(ix,k,'exact',flush=True)
    if check:
        for k,z in data.items():assert z['labels']==labels and checklift(make(tuple(map(int,k)),use_arc),z)
    print(ix,h,len(remaining),sum(not saved(data,o)for o in remaining),'remaining',flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2],sys.argv[3:]==['check'])
