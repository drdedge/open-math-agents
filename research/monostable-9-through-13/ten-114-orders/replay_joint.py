"""Replay the 220-order prerequisite and the supplemental 7689 exclusion."""
import ast
from pathlib import Path
import subprocess
import sys
if not __debug__:
    raise RuntimeError('Enable assertions for verification.')
here=Path(__file__).resolve().parent
top=here.parent
sys.path[:0]=[str(here),str(top/'ten-mixed-orders'),str(top/'ten-physical-roots/model'),str(top/'ten-112-conditions')]
from models import certify,get,trees
from joint_source import model
baseline=subprocess.check_output([sys.executable,'-IB',str(here/'replay.py')],text=True)
rows={}
for line in baseline.splitlines():
    key,_,rest=line.partition(' ')
    if len(key)!=4 or not key.isdigit():continue
    count,orders=rest.split(' ',1)
    orders=ast.literal_eval(orders)
    assert int(count)==len(orders) and all(q.startswith(key)for q in orders)
    assert key not in rows
    rows[key]=set(orders)
assert len(rows)==12 and sum(len(v)for v in rows.values())==220
key='7689'
order=tuple(map(int,key))
m=model(trees[114],order[0],[0,3,8],order)
assert len(m[4])==1631 and certify(m,get(here/'proofs/jointsources-114-038-7689.gz'))
assert len(rows.pop(key))==10
print('Tree 114 prefix 7689 verified with joint sources 0, 3, 8.')
assert len(rows)==11 and len(set.union(*rows.values()))==210
print('Eleven bottom-four branches remain:',sorted(rows))
print('Previously 220 full projection orders, now 210.')
