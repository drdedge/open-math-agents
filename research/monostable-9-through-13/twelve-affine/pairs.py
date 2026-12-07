"""Generate or replay the affine-invariant 12-face pair-deletion exclusion."""
import argparse
import fcntl
import itertools
import json
import lzma
from pathlib import Path
from concurrent.futures import ProcessPoolExecutor
from certify import Search,verify

HERE=Path(__file__).resolve().parent
PAIRS=list(itertools.combinations(range(14),2))
def process(pair,replay=False):
    a,b=pair
    ids=[i for i in range(14) if i not in pair]
    path=HERE/'records'/f'{a:02}-{b:02}.xz'
    if replay:
        data=json.loads(lzma.decompress(path.read_bytes()))
        assert data['ids']==ids and verify(data)==set(range(12))
        return
    lock=path.with_suffix('.lock')
    with lock.open('a') as stream:
        try:fcntl.flock(stream,fcntl.LOCK_EX|fcntl.LOCK_NB)
        except BlockingIOError:return
        data=json.loads(lzma.decompress(path.read_bytes())) if path.exists() else dict(ids=ids,roots={})
        assert data['ids']==ids
        if len(data['roots'])==12:return
        solver=Search(ids)
        for root in range(12):
            if str(root) in data['roots']:continue
            solver.dirs=[k for k in solver.dirs if k[0] not in 'rs']
            solver.dirs.extend(f'r{i}-{root}' for i in range(12) if i!=root)
            solver.dirs.extend(f's{root}-{i}' for i in range(12) if i!=root)
            try:tree=solver.prove([],set(range(12))-{root})
            except RuntimeError as err:
                print(pair,root,str(err),flush=True);continue
            assert verify(dict(ids=ids,roots={str(root):tree}))=={root}
            data['roots'][str(root)]=tree
            tmp=path.with_suffix('.tmp')
            tmp.write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode(),preset=1));tmp.replace(path)
        print(pair,len(data['roots']),'verified roots;',solver.nodes,'search nodes,',flush=True)
def status():
    counts=[len(json.loads(lzma.decompress(p.read_bytes()))['roots']) for p in (HERE/'records').glob('*.xz')]
    print(f'{counts.count(12)}/91 complete, {sum(counts)}/1092 roots verified',flush=True)
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--jobs',type=int,choices=[1,2,3],default=3);p.add_argument('--replay',action='store_true');p.add_argument('--status',action='store_true')
    a=p.parse_args()
    if not a.status:
        with ProcessPoolExecutor(a.jobs) as pool:list(pool.map(process,PAIRS,itertools.repeat(a.replay)))
    status()
