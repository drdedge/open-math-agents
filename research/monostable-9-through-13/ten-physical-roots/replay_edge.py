from pathlib import Path
from itertools import permutations
import json,sys
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'model'))
from focused import get,trees,certify
import edge_prefix
geo=get(root/'ten-ranked/georank-112-1000000000.gz')
cover=lambda key,certs:any(key[:i]in certs for i in range(1,len(key)+1))
prior=[''.join(map(str,o))for o in permutations(range(10),4)if o[0]in(7,8)and not cover(''.join(map(str,o)),geo)]
assert len(prior)==42
db=json.loads((root/'prefixes.json').read_bytes())
for key,name in db.items():
    typ,_,tree,labels,k=name[:-3].split('-')
    assert tree=='112' and key==k and typ=='prefix'
    assert not any(key[:n] in db for n in range(1,len(key)))
    order=tuple(map(int,key));ls=list(map(int,labels))
    assert certify(edge_prefix.model(trees[112],order[0],ls,order),get(root/'model'/name))
    print('Verified tree 112 prefix',key,flush=True)
live=[o for o in prior if not cover(o,db)]
assert live==['7869','7896','8679','8697','8769','8796','8967','8976']
print('Prior 42, now covered',42-len(live),'remaining',len(live),live,flush=True)
