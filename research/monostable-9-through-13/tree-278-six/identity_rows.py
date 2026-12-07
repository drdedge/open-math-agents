"""Screen exact column-cap consequences of S² + S = 4H 1^T."""
from itertools import combinations
def cut(keys,i,J,K):
    assert type(i) is int and 0<=i<9
    assert len(set(J))==len(J) and len(set(K))==len(K)
    assert all(type(k) is int and 0<=k<9 for k in [*J,*K])
    # Every cut here is scaled by 25. J is any set of facet rows and K
    # chooses the affine majorant used for each available column.
    table={key:k for k,key in enumerate(keys)}
    h={};N=9
    def term(key,coefficient):
        if not coefficient:return
        if key not in table:
            assert key[0]+1==key[2]
            return
        index=table[key]
        h[index]=h.get(index,0)+coefficient
    for j in J:
        term((j,0,0),-100)
        term((j,0,i+1),25)
    for k in range(N):
        if k==i:continue
        U=min(15,6*(len(J)-(k in J)))
        L=max(0,15-6*(N-len(J)-(k not in J)))
        if k not in K:
            term((k,0,i+1),5*U)
        else:
            term((k,0,i+1),5*L)
            term(('X',),-6*L)
            for j in J:term((j,0,k+1),30)
    return {k:v for k,v in h.items() if v}

def more(keys,slacks,specs):
    from moment_base import sum_forms as add
    K={key:t for t,key in enumerate(keys)}
    forms=[cut(keys,*spec) for spec in specs]
    for t,(k,i,j) in enumerate(keys[1:],1):
        if not (i and j):continue
        total={v:1 for key,v in K.items() if len(key)==3 and key[1:]==(i,j)}
        # 5D box under two slacks: T_kij <= 3/4 + (3/8) sum_l T_lij.
        forms.append(add((6,{0:1}),(3,total),(-8,{t:1})))
    return forms
