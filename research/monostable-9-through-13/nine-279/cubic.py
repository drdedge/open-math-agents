"""Diagonal third facet moments Z=H E[s^3]/4 and exact divergence."""
from moment_base import sum_forms as add
def append_keys(keys,name):
    if name.endswith('_t'):
        for h in map(int,name.split('_')[0][1:]):
            keys.extend((k,h+1,h+10) for k in range(9) if k!=h)
def add_rows(keys,name,eq,pos):
    if not name.endswith('_t'):return
    lookup={v:i for i,v in enumerate(keys)}
    pairs={(a,b):i for i,(a,b) in enumerate((a,b) for a in range(9) for b in range(a,9))}
    def product(s,a,b):
        t=pairs[min(a,b),max(a,b)]
        return {45*k+t:v for k,v in s.items()}
    for h in map(int,name.split('_')[0][1:]):
        total2={lookup[k,h+1,h+1]:1 for k in range(9) if k!=h}
        totalz={lookup[k,h+1,h+10]:1 for k in range(9) if k!=h}
        pos.append(add((90,{0:1}),(-20,totalz),(-3,total2)))
        for numerator in (4,5,6):
            # Cauchy: E_P[s^3] >= 2b E_P[s^2] - b^2 for b=numerator/4.
            pos.append(add((320,totalz),(-16*(3*numerator-3),total2),
                           (30*numerator**2-32*(3*numerator-3),{0:1})))
        for a in range(9):
            pieces=[(20,product({lookup[k,h+1,h+10]:1},a,k)) for k in range(9) if k!=h]
            eq.append(add(*pieces,(3,product(total2,a,h)),(6,product({0:1},a,h))))
        for k in range(9):
            if k==h:continue
            mass={lookup[k,0,0]:1}
            s={lookup[k,0,h+1]:1}
            t={lookup[k,h+1,h+1]:1}
            z={lookup[k,h+1,h+10]:1}
            pos.extend((z,add((1,t),(-1,z))))
            for v in (1,2,3):
                pos.append(add((4,z),(-2*v,t),(v*v,s)))
                pos.append(add((4,t),(-4,z),(-8*v,s),(2*v,t),(4*v*v,mass),(-v*v,s)))
