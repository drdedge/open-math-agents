from itertools import combinations
from pathlib import Path
import json,gzip,sys
from gram_verify import BASIS as E,symmetric_form as form,positive_definite
P=[0,0,1,2,3,5,6,7]
def vec(*terms):
    return tuple(sum(x*t[k] for x,t in terms) for k in range(9))
def start():
    fs=[form(E[i],vec((1,E[p]),(-1,E[i]))) for i,p in enumerate(P,1)]
    d=[0]
    for p in P:d.append(d[p]+1)
    for i,p in enumerate(P,1):
        for k,dep in enumerate(d):
            if dep<d[i]-1:fs.append(form(E[i],vec((1,E[i]),(-1,E[k]))))
            elif dep==d[i]-1 and k!=p:fs.append(form(E[i],vec((1,E[p]),(-1,E[k]))))
    fs.append(form(E[0],vec((-1,E[0]),(-3,E[7]))))
    fs.extend(form(E[0],vec((1,E[k]),(-1,E[7]))) for k in range(9) if k!=7)
    return fs
def outcomes(fs,i,w):
    assert type(i)is int and 0<=i<9 and len(w)==9 and all(type(x)is int for x in w)
    ids=[k for k in range(9) if k!=i]
    for a,b in combinations(ids,2):
        for c in ids:
            if c in (a,b):continue
            rows=[form(w,vec((-5,E[i]),(-6,E[a]),(-6,E[b]),(-3,E[c]))),
                  form(w,vec((1,E[c]),(-1,E[a]))),form(w,vec((1,E[c]),(-1,E[b])))]
            rows.extend(form(w,vec((1,E[k]),(-1,E[c]))) for k in ids if k not in (a,b,c))
            yield f'{a},{b},{c}',fs+rows
def replay(fs,node):
    if isinstance(node,list):
        assert len(node)==len(fs) and all(type(x)is int and x>=0 for x in node)
        Q=[[-sum(w*F[a][b] for w,F in zip(node,fs)) for b in range(9)]for a in range(9)]
        assert positive_definite(Q)
        return 1
    pairs=dict(outcomes(fs,node['i'],node['w']))
    assert set(pairs)==set(node['leaves'])
    return sum(replay(rows,node['leaves'][key]) for key,rows in pairs.items())
if __name__=='__main__':
    root=Path(__file__).resolve().parent
    data=json.loads(gzip.decompress((root/'cap-254-7.json.gz').read_bytes()))
    fs=start()
    pairs=dict(outcomes(fs,0,vec((2,E[0]),(5,E[1]))))
    assert set(data)<=set(pairs)
    print('Verified',sum(replay(pairs[k],v) for k,v in data.items()),'integer matrix leaves for',len(data),'of',len(pairs),'capped support alternatives.')
    remaining=sorted(set(pairs)-set(data))
    print('Unresolved capped alternatives:',remaining)
