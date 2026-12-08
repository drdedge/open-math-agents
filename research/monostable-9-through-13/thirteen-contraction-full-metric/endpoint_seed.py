"""Start continuation from a relabelled endpoint deletion proof."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cover import *
from affine import geom
def seed_at(t):
    dr=edge[1] if t==0 else edge[0]
    old=[i for i in range(14) if i!=dr]
    labels=[i for i in range(14) if i not in edge]+[next(i for i in edge if i!=dr)]
    perm=[labels.index(i) for i in old]
    adj=geom(old)[2]
    records=json.loads(lzma.decompress((D/'monostable-affine/single-deletions.json.xz').read_bytes()))
    source=records[dr]['roots']
    def rename(k):
        if k.startswith('d'):
            d=list(map(int,k[1:].split(',')));d[0]*=10
            return 'd'+','.join(map(str,d))
        i,j=map(int,k[1:].split('-'))
        return f'{k[0]}{perm[i]}-{perm[j]}'
    def change(node):
        if isinstance(node,list):return [rename(k) for k in node]
        if 'cycle' in node:return {'cycle':[perm[i] for i in node['cycle']]}
        return dict(face=perm[node['face']],children=[change(c) for c in node['children']])
    faces=[[] for i in old]
    for i in range(13):faces[perm[i]]=[f'b{perm[i]}-{perm[j]}' for j in sorted(adj[i])]
    return {str(perm[int(k)]):change(v) for k,v in source.items()},faces
if __name__=='__main__':
    start=F(int(sys.argv[1]))
    sign=1 if start==0 else -1
    end=F(sys.argv[2]) if len(sys.argv)>2 else start+sign*F(1,4)
    assert 0<=end<=1 and (end-start)*sign>0
    seed=seed_at(start)
    pos=start;step=F(1,32)
    while pos!=end:
        step=min(step,abs(end-pos))
        a,b=sorted((pos,pos+sign*step))
        attempt=cover(a,b,seed)
        if not attempt:
            step/=2
            print('retry',pos,step,flush=True)
            if step<F(1,1024):break
            continue
        pos+=sign*step;seed=attempt
