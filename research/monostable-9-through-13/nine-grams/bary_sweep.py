from bary_lift import *
from robust import leaf,query
from pathlib import Path
def one(k,tree,root,omit):
    target=Path(f'bary-parts/{k}-{root}-{int(omit)}.json')
    if target.exists():return True
    fs=branch(base(tree),0,E[0],root)
    z=leaf(fs)
    if z is None:
        for i in range(N):
            z=query(fs,i,skip=[i] if omit else [])
            if z:
                if omit:z['omit']=True
                break
    if z is None:
        for labels in ([0,1],[0,2],[0,1,2],[0,1,2,3,4]):
            candidate=solve(tree,root,labels,omit)
            if isinstance(candidate,dict):
                z={'bary':candidate};break
    if z is None:return False
    target.parent.mkdir(exist_ok=True)
    target.write_text(json.dumps(z,separators=(',',':')))
    return True
if __name__=='__main__':
    trees=rooted_trees();omit=bool(int(sys.argv[1]))
    for k in map(int,sys.argv[2:]):
        successes=[j for j in range(N) if one(k,trees[k],j,omit)]
        print('SHAPE',k,successes,flush=True)
