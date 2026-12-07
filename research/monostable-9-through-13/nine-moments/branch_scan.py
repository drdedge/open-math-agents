"""Certify easy outcomes of an additional ray split using the ordinary Gram tree test."""
import sys,json,gzip
from pathlib import Path
from moment_base import TREES
parent=Path(__file__).resolve().parent
sys.path.insert(0,str(parent.parent/'nine-grams'))
from robust import E,form,base,leaf,query
from deepen import branch
from verify import verify_tree
def run(idx,j,i,c):
    import numpy as np
    w=np.array(c)
    p=TREES[idx];folder=parent/'splits'/f'{idx}-{j}';folder.mkdir(parents=True,exist_ok=True)
    (folder/'query.json').write_text(json.dumps([i,c]))
    fs=branch(base(p),0,E[0],j)
    for k in range(9):
        fs2=branch(fs,i,w,k)
        z=leaf(fs2)
        if not z:
            for h in range(9):
                z=query(fs2,h,skip=[h])
                if z:
                    z['omit']=True;break
        if z:(folder/f'gram-{k}.json.gz').write_bytes(gzip.compress(json.dumps(z).encode(),mtime=0))
        print(idx,j,k,bool(z),flush=True)
if __name__=='__main__':run(int(sys.argv[1]),int(sys.argv[2]),int(sys.argv[3]),list(map(int,sys.argv[4:])))
