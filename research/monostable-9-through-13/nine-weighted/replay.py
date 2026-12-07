"""Check all support branches and report partial and complete nine-tree exclusions."""
import gzip,json,sys
from pathlib import Path
from dual_check import verify
from moment_base import TREES
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'nine-grams'))
from verify import BASIS,N,symmetric_form,verify_tree,canonical_shape
def gram_branch(parents,j,proof):
    def sub(a,b):return tuple(x-y for x,y in zip(a,b))
    direction=tuple(-x-3*y for x,y in zip(BASIS[0],BASIS[j]))
    fs=[symmetric_form(BASIS[0],direction)]
    fs.extend(symmetric_form(BASIS[0],sub(BASIS[k],BASIS[j]))for k in range(N)if k!=j)
    return verify_tree(parents,proof,True,extra_forms=fs,mode='mixed')
def check(k):
    tr=TREES[k]
    found=[]
    for j in range(9):
        g=HERE/'gram-parts'/f'{k}-{j}.json.gz'
        if g.exists():
            gram_branch(tr,j,json.loads(gzip.decompress(g.read_bytes())));found.append(j);continue
        paths=sorted(HERE.glob(f'dual-{k}-*-{j}.json.gz'))
        if paths:
            d=json.loads(gzip.decompress(paths[0].read_bytes()))
            assert d['j']==j and d['tree']==k
            assert not d.get('extra')
            verify(d);found.append(j)
        elif (HERE/'splits'/f'{k}-{j}'/'query.json').exists():
            from branch_replay import check as branch_check
            if branch_check(k,j):found.append(j)
    from orbit import orbit_key
    allowed={orbit_key(tr,j)for j in found}
    found=[j for j in range(9)if orbit_key(tr,j)in allowed]
    print('Tree',k,tr,'certified root minima',found,flush=True)
    return len(found)==9
if __name__=='__main__':
    ks=list(map(int,sys.argv[1:])) or sorted(set(int(p.name.split('-')[1])for p in HERE.glob('dual-*.json.gz')))
    print('Completely excluded trees',[k for k in ks if check(k)])
