"""Verify every possible support minimizer for the terminal fork."""
import gzip,json
from pathlib import Path
import sys
from dual_check import verify as check_dual
from moment_base import TREE,TREES
HERE=Path(__file__).resolve().parent

def main():
    tree=TREES[TREE]
    assert TREE==284 and tree==[0,1,2,3,4,5,6,6]
    sys.path.insert(0,str(HERE.parent/'nine-grams'))
    from verify import BASIS,N,symmetric_form,verify_tree
    for j in range(4):
        path=HERE.parent/'nine-moments/gram-parts'/f'284-{j}.json.gz'
        certificate=json.loads(gzip.decompress(path.read_bytes()))
        f=tuple(-a-3*b for a,b in zip(BASIS[0],BASIS[j]))
        rows=[symmetric_form(BASIS[0],f)]
        rows.extend(symmetric_form(BASIS[0],tuple(x-y for x,y in zip(BASIS[k],BASIS[j]))) for k in range(N) if k!=j)
        verify_tree(tree,certificate,True,extra_forms=rows,mode='mixed')
    for j in (4,5,6,7):
        path=HERE/f'local-dual-m012-{j}.json.gz'
        cert=json.loads(gzip.decompress(path.read_bytes()))
        assert cert['name']=='m012' and cert['j']==j
        check_dual(cert)
    # Swapping terminal siblings carries the j=8 physical conditions into j=7.
    perm=[0,1,2,3,4,5,6,8,7]
    assert perm[0]==0 and sorted(perm)==list(range(9))
    assert all(tree[perm[i]-1]==perm[p] for i,p in enumerate(tree,1))
    print('All nine root minimizers excluded for tree 284.')
if __name__=='__main__':main()
