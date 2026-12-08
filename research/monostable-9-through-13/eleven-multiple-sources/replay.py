"""Canonical-label and standard capped-dual replay for the eleven-face spine sweep."""
from pathlib import Path
import gzip,json,sys
HERE=Path(__file__).resolve().parent
R=HERE.parent
sys.path[:0]=[str(R/'eleven-source-witnesses'),str(R/'eleven-face')]
from verify import trees
from verify_cap import replay

def visit(t,arr,p=0):
    for child in t:
        arr.append(p);visit(child,arr,len(arr))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with assertions enabled')
    forest=trees(11);assert len(forest)==len(set(forest))==1842
    for f in sorted(HERE.glob('cert-*.json.gz')):
        k=int(f.name.split('-')[1]);a=[];visit(forest[k],a)
        z=json.loads(gzip.decompress(f.read_bytes()))
        assert a==z['parents'] and len(z['labels'])==3
        replay(f)
        print('whole-tree exclusion',str(k)+':',a)
