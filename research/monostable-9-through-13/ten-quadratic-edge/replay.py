"""Verify the supports, physically tested prefixes, and ordered survivor counts."""
from pathlib import Path
from itertools import permutations
import gzip,json,subprocess,sys
if not __debug__:raise RuntimeError('Enable assertions for verification')
here=Path(__file__).resolve().parent;top=here.parent;proofs=here/'proofs'
sys.path[:0]=[str(here),str(top/'ten-mixed-orders'),str(top/'ten-physical-roots/model'),str(top/'ten-112-conditions')]
from models import model as augmented,trees,certify,get
from edge_prefix import model as first
from quadratic_model import model as quad
from rankcov import original,added
from primitives import sym,unit
from rules import combine
from verify import cert
lines=subprocess.check_output([sys.executable,'-IB',str(here/'ranked.py')],text=True)
ranked={int(v[0]):v[1:] for v in (row.split()for row in lines.splitlines())}
manifest=json.loads((here/'manifest.json').read_text())
weak=set(map(tuple,json.loads((top/'ten-physical-roots/remaining-ten.json').read_text())))
whole=[]
for t in (113,114,324,431):
    assert trees[t]in weak and t!=112
    p=trees[t];seen=[]
    for key,mode,labels,quadratic,name in manifest[str(t)]:
        order=tuple(map(int,key));ls=list(map(int,labels));j=order[0];z=get(proofs/name)
        if mode=='augmented':m=augmented(p,j,ls,order,'augmented')
        elif mode=='first':m=first(p,j,ls,order)
        else:
            assert mode in ('quadratic','compressed')
            q=list(map(int,quadratic));m=quad(p,j,ls,order,q)
            if mode=='compressed':
                n,E,R,G,C=m;cs=[]
                for d,packed in C:
                    if d<=10 or d%10:cs.append((d,packed));continue
                    keep=[i for i in range(d)if i%10 in set([0,j,*q,p[j-1]])]
                    cs.append((len(keep),[packed[b*(b+1)//2+a]for u,b in enumerate(keep)for a in keep[:u+1]]))
                m=n,E,R,G,cs
        assert certify(m,z)
        seen.append(key)
    live=[k for k in ranked[t]if not any(k.startswith(s)for s in seen)]
    print(t,'whole supports',sorted(s for s in seen if len(s)==1),'canonical bottom-four orders',len(ranked[t]),'to',len(live),live,flush=True)
    if not live:
        whole.append(t)
        print(f'physical extension tree {t}: {list(p)}',flush=True)
    if t!=431:continue
    ax=[sym(unit[0],u)for u in unit];full=[]
    for key in live:
        db=get(proofs/f'fullnext-{t}-{key}.gz')
        for q,z in db.items():
            o=tuple(map(int,q));assert q.startswith(key)and len(o)==len(set(o))
            fs=original(p,o[0])+added(p,o[:4])
            for u in range(4,len(o)):
                fs.extend(combine((1,ax[h]),(-1,ax[o[u]]))for h in range(10)if h not in o[:u+1])
            assert cert(fs,z)
        # The root has strictly largest projection. Both interchangeable
        # terminal siblings are already marked in each bottom-four prefix.
        for suffix in permutations(sorted(set('123456789')-set(key))):
            q=key+''.join(suffix)+'0'
            if not any(q.startswith(x)for x in db):full.append(q)
    assert len(full)==25
    print('431 full projection orders remaining',len(full),flush=True)
assert whole==[113,324]
assert len(weak)-1-len(whole)==46
print('whole-tree survivors after quadratic and mixed tests:',len(weak)-1-len(whole),flush=True)
subprocess.run([sys.executable,'-IB',str(here/'edge_controls.py')],check=True)
