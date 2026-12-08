"""Standalone replay of the physical exclusions, controls, and primal barrier."""
import subprocess,sys
from pathlib import Path
from collections import Counter
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root/'model'))
from focused import B,trees,model,certify,covered,get,json
from physical_primal import check
from controls import replay as control_replay
from verify_cap import equalities,forms,pairs,D,definite
from lifted_ranges import cuts
live=set(map(tuple,json.loads((root/'remaining-ten.json').read_bytes())))
assert len(live)==49
haves={}
m=root/'model'
for t,fn,labels in [(112,'path-0124-112.gz',None),(142,'focus-142-01.gz',[0,1]),(216,'path-0124-216.gz',None),(480,'focus-480-01.gz',[0,1])]:
    have=set()
    for j,z in get(m/fn).items():
        j=int(j);p=trees[t];path=B.paths(p)[j]
        assert len(path)>4
        if labels is None:
            other=next((k for k in range(1,10)if p[k-1]==0 and k!=path[1]),path[3])
            ls=list(dict.fromkeys([*path[:3],other]))
        else:ls=labels
        assert certify(model(p,j,ls),z);have.add(j)
    haves[t]=have
    print(f'{t}: physical exclusions {sorted(have)}; whole tree {covered(p,have)}; in 49 {p in live}',flush=True)
assert haves=={112:{6,9},142:{7},216:{6,9},480:{6,7,8,9}}
assert sum(len(js)for t,js in haves.items()if trees[t]in live)==5
assert not any(covered(trees[t],js)for t,js in haves.items()if trees[t]in live)
for j in (6,9):
    p=trees[216];f=root/'ten-gram-supports';z=get(f/'lift-data'/f'216-{j}.gz')
    assert tuple(z['parents'])==p and z['labels'] and z['omit'] is True
    fs=forms(p,j)+cuts(p,j,get(f/'ranges'/f'216-{j}.gz'),z.get('limit',36))
    n,eq=equalities(z['labels']);assert len(z['weights'])==n and len(z['equal'])==len(eq)
    ms=[]
    for w in z['weights']:
        assert len(w)==len(fs) and all(type(v)==int and v>=0 for v in w)
        ms.append([-2*sum(v*f[a]for v,f in zip(w,fs))for a in range(D)])
    for w,e in zip(z['equal'],eq):
        assert type(w)==int
        for u,c in e.items():
            b,k=divmod(u,D);ms[b][k]-=w*c*(1+(pairs[k][0]==pairs[k][1]))
    assert all(definite(M)for M in ms)
print('216: independent earlier lifts verified for both 6 and 9',flush=True)
subprocess.run([sys.executable,'-IB',str(root/'orders.py')],check=True)
check(model(trees[431],4,[0,1,2]),get(m/'physical-primal-431-4-012.gz'))
print('431: exact feasible physical Gram relaxation at support 4, sources 0,1,2',flush=True)
duals=get(m/'control-duals.gz')
for idx,(mode,dual) in duals.items():assert trees[int(idx)]in live and control_replay(int(idx),mode,dual)
count=Counter(mode for mode,_ in duals.values());assert count=={'foot':17,'affine':11}
print(f'{len(duals)} fixed normal controls excluded ({dict(count)}); no extra tree exclusions',flush=True)

subprocess.run([sys.executable,"-IB",str(root/"replay_edge.py")],check=True)
