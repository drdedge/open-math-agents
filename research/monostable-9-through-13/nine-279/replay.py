"""Verify Gram and lifted moment exclusions for tree 279."""
import gzip,json,sys
from pathlib import Path
from dual_check import verify as verify_dual
from moment_base import TREES
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'nine-grams'))
from verify import BASIS,N,symmetric_form,verify_tree
def replay(compact=False,require_all=False):
    found=[]
    for j in range(9):
        g=here.parent/'nine-moments'/'gram-parts'/f'279-{j}.json.gz'
        if g.exists():
            proof=json.loads(gzip.decompress(g.read_bytes()))
            fs=[symmetric_form(BASIS[0],tuple(-x-3*y for x,y in zip(BASIS[0],BASIS[j])))]
            fs.extend(symmetric_form(BASIS[0],tuple(x-y for x,y in zip(BASIS[k],BASIS[j]))) for k in range(N) if k!=j)
            verify_tree(TREES[279],proof,True,extra_forms=fs,mode='mixed')
            found.append(j); continue
        if compact:
            c=here/'compact-data'/f'compact-{j}.json.gz'
            if c.exists():
                from compact_check import verify
                d=json.loads(gzip.decompress(c.read_bytes()))
                assert d['j']==j
                verify(d);found.append(j)
            continue
        paths=sorted(here.glob(f'local-dual-*-{j}.json.gz'))
        if paths:
            d=json.loads(gzip.decompress(paths[0].read_bytes()))
            assert d['j']==j
            verify_dual(d);found.append(j)
    print('Tree 279 verified root minima',found)
    if require_all:assert found==list(range(9))
if __name__=='__main__':replay('--compact' in sys.argv,'--require-all' in sys.argv)
