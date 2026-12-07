from pathlib import Path
import json,sys,gzip
from verify import shapes,canonical_shape,height
def parents(shape):
    stack=[];p=[]
    for token in shape:
        if token=='(':
            i=len(p)+bool(stack)
            if stack:p.append(stack[-1])
            stack.append(i)
        else:stack.pop()
    # Label in lexicographically smallest BFS parent order, via exhaustive shape enumeration in generator.
    return p
from search import rooted_trees
ts=rooted_trees()
with open(sys.argv[1],'w')as out:
    for k,tr in enumerate(ts):
        for omit in (0,1):
            paths=[Path(f'bary-parts/{k}-{j}-{omit}.json')for j in range(9)]
            if all(p.exists()for p in paths):
                z={'i':0,'w':[1]+[0]*8,'min':True,'branches':[json.loads(p.read_text())for p in paths]}
                out.write(json.dumps(dict(index=k,parents=tr,proof=z,mode='mixed'))+'\n')
