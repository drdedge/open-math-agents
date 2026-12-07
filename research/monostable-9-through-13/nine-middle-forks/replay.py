"""Check all nine choices of minimum support for each specified tree."""
import gzip
import json
from pathlib import Path
import sys
from dual_check import verify as verify_dual
from moment_base import TREES
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'nine-grams'))
from verify import BASIS,N,symmetric_form,verify_tree

def run(tree):
    for j in range(N):
        gram=HERE/'gram-parts'/f'{tree}-{j}.json.gz'
        if gram.exists():
            forms=[symmetric_form(BASIS[0],tuple(-a-3*b for a,b in zip(BASIS[0],BASIS[j])))]
            forms.extend(symmetric_form(BASIS[0],tuple(a-b for a,b in zip(BASIS[h],BASIS[j]))) for h in range(N) if h!=j)
            verify_tree(TREES[tree],json.loads(gzip.decompress(gram.read_bytes())),True,extra_forms=forms,mode='mixed')
        else:
            path,=HERE.glob(f'dual-{tree}-*-{j}.json.gz')
            data=json.loads(gzip.decompress(path.read_bytes()))
            assert data['tree']==tree and data['j']==j
            verify_dual(data)
    print('Verified all nine support minima for tree',tree,flush=True)
if __name__=='__main__':
    assert __debug__
    for tree in (280,281):
        run(tree)
