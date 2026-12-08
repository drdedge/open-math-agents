"""Verify the bottom-four and full-order refinement for ten-face tree 114."""
import ast,subprocess,sys
from pathlib import Path
from itertools import permutations
if not __debug__:raise RuntimeError('Enable assertions for replay.')
here=Path(__file__).resolve().parent
top=here.parent
sys.path[:0]=[str(here),str(top/'ten-mixed-orders'),str(top/'ten-physical-roots/model'),str(top/'ten-112-conditions')]
from models import get,trees,certify
from fasttent import model
from rankcov import original,added
from verify import cert
from primitives import sym,unit
from rules import combine
p=trees[114];proofs=here/'proofs'
assert p==(0,0,0,3,4,5,6,7,8)
frozen=subprocess.check_output([sys.executable,'-IB',str(top/'ten-quadratic-edge/replay.py')],text=True)
baseline=next(row for row in frozen.splitlines()if row.startswith('114 whole supports '))
keys=ast.literal_eval(baseline.split(' to 13 ')[1])
key='7685';o=tuple(map(int,key))
assert certify(model(p,o[0],[0,3],o,[0,3]),get(proofs/f'fasttent-114-03-03-{key}.gz'))
keys.remove(key);assert len(keys)==12
print('Tree 114 prefix 7685 excluded; 12 canonical bottom-four orders remain.',flush=True)
ax=[sym(unit[0],u)for u in unit];total=0;duals=0
for key in keys:
    db=get(proofs/f'fullnext-114-{key}.gz')
    for q,z in db.items():
        o=tuple(map(int,q));assert q.startswith(key)and len(o)==len(set(o))
        fs=original(p,o[0])+added(p,o[:4])
        for u in range(4,len(o)):
            fs.extend(combine((1,ax[h]),(-1,ax[o[u]]))for h in range(10)if h not in o[:u+1])
        assert cert(fs,z)
    remaining=[]
    for tail in permutations(sorted(set('123456789')-set(key))):
        q=key+''.join(tail)+'0'
        if q.index('1')>q.index('2'):continue
        if not any(q.startswith(s)for s in db):remaining.append(q)
    duals+=len(db);total+=len(remaining)
    print(key,len(remaining),remaining,flush=True)
assert (duals,total)==(138,220)
print('138 exact Gram duals; 220 full projection orders remain.',flush=True)
