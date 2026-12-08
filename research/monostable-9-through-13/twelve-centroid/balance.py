from itertools import product
from fractions import Fraction as F
from feasible import chain
from verify_cap import forms,pairs
def balanced(par):
    dep=[0];arm=[0]
    for i,k in enumerate(par,1):
        dep.append(dep[k]+1)
        arm.append(arm[k] if k else i)
    arms=sorted(set(a for a,d in zip(arm,dep) if d>=4))
    if len(arms)<2:return False
    for negative in arms:
        vec=[(chain[min(d,5)][0],chain[min(d,5)][1]*(-1 if a==negative else 1)) for a,d in zip(arm,dep)]
        pos=[i for i,d in enumerate(dep) if d==4 and arm[i]!=negative]
        neg=[i for i,d in enumerate(dep) if d==4 and arm[i]==negative]
        zer=[i for i,d in enumerate(dep) if d>=5]
        M=2*min(len(pos),len(neg))+len(zer)
        if M<3:continue
        indices=[*pos[:min(len(pos),len(neg))],*neg[:min(len(pos),len(neg))],*zer]
        assert all(3*sum(vec[i][c] for i in indices)==-vec[0][c]*M for c in range(2))
        T=[(1 if i==j else 2)*sum(x*y for x,y in zip(vec[i],vec[j])) for i,j in pairs]
        if all(sum(r*x for r,x in zip(row,T))>=0 for row in forms(par,-1)):return True
    return False
if __name__=='__main__':
    import json
    from pathlib import Path
    targets=json.loads(Path('targets.json').read_text())
    checked=[]
    for k,p in targets.items():
        dep=[0]
        for i in p:dep.append(dep[i]+1)
        if sum(d>=5 for d in dep)<3 and balanced(p):checked.append(int(k))
    print('additional feasible',len(checked))
    Path('balanced.json').write_text(json.dumps(checked))
