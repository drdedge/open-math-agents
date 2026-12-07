from pathlib import Path
import json,gzip,sys
from primitives import definite,D
from rules import shape_rows,paths
HERE=Path(__file__).resolve().parent
def cert(fs,du):
    assert du and all(type(i)==type(w)==int and 0<=i<len(fs)and w>0 for i,w in du)
    return definite([-sum(w*fs[i][t]for i,w in du)for t in range(D)])
def marked(p,j):
    def go(i):return (i==j,tuple(sorted(go(k)for k,par in enumerate(p,1)if par==i)))
    return go(0)
def covered(p,js):
    have={marked(p,j)for j in js}
    return all(len(path)<=4 or marked(p,i)in have for i,path in enumerate(paths(p)))
if __name__=='__main__':
    trees=json.loads((HERE/'targets.json').read_bytes());allids=[]
    for f in sorted((HERE/'data').glob('*.gz')):
        k=f.stem;p=tuple(trees[k]);data=json.loads(gzip.decompress(f.read_bytes()))
        for j,du in data.items():assert cert(shape_rows(p,int(j)),du)
        if covered(p,map(int,data)):allids.append(int(k))
    print('Fully excluded',len(allids),sorted(allids))
