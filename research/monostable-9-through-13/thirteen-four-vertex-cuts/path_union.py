"""Replay the path-plane certificates and apply the nested hull test to the remainder."""
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from sandwich import Hulls,base,combinations,dot


def main(supplement=False):
    if not __debug__:raise RuntimeError('Enable assertions.')
    directory=HERE.parent/'thirteen-path-cuts'
    if not supplement:
        subprocess.run([sys.executable,'-IB',str(directory/'run.py')],check=True)
    ledger=json.loads((directory/'certificates.json').read_text())
    assert [tuple(pair) for pair,_ in ledger]==list(combinations(range(14),2))
    separate=added=total=0
    missing=[]
    for pair,record in ledger:
        open_paths=[]
        for a,b,c,stage in record:
            total+=1
            if stage:separate+=1
            else:open_paths.append((a,b,c))
        if not open_paths:continue
        ns=[n for i,n in enumerate(base.N) if i not in pair]
        pts,vol,mom=base.geom(ns,[dot(n,n) for n in ns])
        vs,fs=list(pts),list(pts.values())
        hulls=Hulls(vs,fs,ns,vol,mom)
        for path in open_paths:
            if len(hulls.check(path))>=2:
                added+=1
            else:
                missing.append([pair,path])
        hulls.reset()
    cone_cases={(7,9,17),(7,14,17)}
    cone_dir=HERE.parent/'thirteen-path-cones'
    cone_count=0
    unresolved=[]
    for pair,path in missing:
        if tuple(pair)==(7,13) and path in cone_cases:
            program=("import json,sys;sys.path.insert(0,sys.argv[1]);import replay;"
                     "assert replay.verify_path(tuple(json.loads(sys.argv[2])))")
            subprocess.run([sys.executable,'-IB','-c',program,str(cone_dir),json.dumps(path)],check=True)
            cone_count+=1
        else:
            unresolved.append([pair,path])
    assert total==4917 and separate+added+cone_count+len(unresolved)==total
    print(f'Plane certificates {separate}; additional convex hull certificates {added}.')
    print(f'Positive-cone certificates on the remaining paths {cone_count}.')
    print(f'Together {separate+added+cone_count} / {total} path families; {len(unresolved)} unresolved.')
    assert not unresolved


if __name__=='__main__':
    main(supplement='--supplement' in sys.argv)
