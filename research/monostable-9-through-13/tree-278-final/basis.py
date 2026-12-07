import math
from moment_base import rows,TREES
tri=[(i,j) for i in range(9) for j in range(i,9)]
nt=len(tri)
pairs={ij:i for i,ij in enumerate(tri)}
def pack(M):
    return {i:int(M[a,b])*(1 if a==b else 2) for i,(a,b) in enumerate(tri) if M[a,b]}
def cleaner(r):
    div=math.gcd(*[abs(x)for x in r.values()]) or 1
    return {i:v//div for i,v in r.items() if v}
def dot(c,d):
    return {(nt*k+j):v*t for k,v in c.items() for j,t in d.items() if v*t}
def t(v):return dict(v)

def model(j,name):
    from moment_base import TREE
    idx,branches,first,full=TREE,[[0,j]],False,False
    parents=TREES[idx]
    fs=rows(parents,branches,ordered=True,minimize=True)
    from moment_base import ANCESTOR,ancestor_forms
    if ANCESTOR:fs.extend(ancestor_forms(parents))
    # X, then Wk=3wkX, then U0i and Uii, optionally Uij .
    keys=[('X',)]+[(k,0,0)for k in range(9)]
    ijs=[(0,i)for i in range(1,10)] if first else []
    if name.startswith(('f','a','m','b','w')):
        if name not in ['first','full']:
            xs=list(map(int,name.split('_')[0][1:]))
            ijs=[(0,i+1)for i in xs]+[(i+1,i+1)for i in xs]
    if name.startswith(('m','w')):
        ijs.extend((i+1,j+1) for i in xs for j in xs if i<j)
    if full:ijs+=[(i,j)for i in range(1,10) for j in range(i,10)]
    for i,j in ijs:
        keys.extend((k,i,j)for k in range(9)if k+1 not in (i,j))
    from moment_base import CUBIC
    for label in CUBIC:
        assert label in xs and len(CUBIC)==len(set(CUBIC))
        keys.extend((k,-1-label,-1-label) for k in range(9) if k!=label)
    K={k:i for i,k in enumerate(keys)}
    nv=nt*len(keys)
    eq=[];R=[]
    pos=[{0:1}]
    def var(k,i,j):
        u=K.get((k,i,j))
        return {} if u is None else {u:1}
    def add(*ws):
        r={}
        for w,v in ws:
            for u,z in v.items():r[u]=r.get(u,0)+w*z
        return {u:z for u,z in r.items()if z}
    def total(i,j):return add(*[(1,var(k,i,j))for k in range(9)])
    identities=[add((1,total(0,0)),(-3,{0:1}))]
    for k in range(9):
        m=var(k,0,0)
        pos+=[m,add((3,{0:1}),(-4,m))]
    for i,j in ijs:
        if i==0:identities.append(add((1,total(i,j)),(-3,{0:1})))
        if i==j:pos.append(add((6,{0:1}),(-1,total(i,i))))
        for k in range(9):
            z=var(k,i,j)
            if not z:continue
            pos.append(z)
            m=var(k,0,0)
            if i==0:pos.append(add((4,m),(-1,z)))
            else:
                pos.append(add((4,var(k,0,i)),(-1,z)))
                if i!=j:pos.append(add((4,var(k,0,j)),(-1,z)))
                pos.append(add((16,m),(-4,var(k,0,i)),(-4,var(k,0,j)),(1,z)))
    for i,j in ijs:
        if i!=j:continue
        pos.append(add((3,total(i,i)),(-10,{0:1})))
        for k in range(9):
            if k+1==i:continue
            for t in (1,2,3):
                pos.append(add((1,var(k,i,i)),(-2*t,var(k,0,i)),(t*t,var(k,0,0))))
    if name.startswith(('b','w')):
        _,faces,num,den,orientation=name.split('_')
        positive_side=int(orientation)
        assert positive_side in (1,-1)
        pos.append(add(*[(positive_side*int(den),var(int(k),0,0)) for k in faces],(-positive_side*int(num),{0:1})))
    if name.startswith(('a','m')):
        from moment_base import adjacencies
        from ranges import scalar_rows
        pos.extend(scalar_rows(keys,adjacencies()))
    if CUBIC:
        from cubic import extra
        plus,vector_eq=extra(keys,CUBIC,add,var,total,dot,pairs)
        pos.extend(plus);eq.extend(vector_eq)
    from moment_base import RANGEPICKS
    if RANGEPICKS:
        from range_cuts import options as range_options
        opts=list(range_options(keys,idx,branches[0][-1]))
        assert all(type(h)is int and 0<=h<len(opts)for h in RANGEPICKS)
        pos.extend(opts[h]for h in RANGEPICKS)
    from moment_base import PHASE
    for k,i,j,num,den,side in PHASE:
        assert 0<=k<9 and 0<=i<=j<=9 and den>0 and side in (-1,1)
        pos.append(add((side*den,var(k,i,j)),(-side*num,{0:1})))
    from moment_base import CUT4
    from pyramid4 import scalar as cap4
    pos.extend(cap4(keys,spec)for spec in CUT4)
    for h in identities:
        eq.extend(dot(h,{t:1}) for t in range(nt))
    for i,j in [(0,0),*ijs]:
        for a in range(9):
            T={}
            for k in range(9):
                Z=var(k,i,j)
                T.update(dot(Z,{pairs[tuple(sorted((a,k)))]:1}))
            for s in (i,j):
                if s:
                    u=pairs[tuple(sorted((a,s-1)))]
                    T[u]=T.get(u,0)+1
            eq.append(T)
    def new(r):
        q=cleaner(r)
        if q:R.append(q)
    for h in pos:
        for F in fs:new(dot(h,F))
        for a in range(9):new(dot(h,{pairs[a,a]:1}))
    from rules import ray_rows
    for r in ray_rows(keys,branches[0][-1]):new(r)
    if name.startswith(('a','m')):
        from moment_base import adjacencies,probes
        from ranges import ray_range_rows
        for r in ray_range_rows(keys,branches[0][-1],adjacencies()):new(r)
    if name.startswith('m'):
        from mixed_rays import mixed_ray_rows
        for r in mixed_ray_rows(keys,probes(branches[0][-1]),xs):new(r)
    from moment_base import PRODUCTS
    if PRODUCTS:
        from product_rows import rows as prod_rows
        for r in prod_rows(keys,xs,fs,PRODUCTS):new(r)
    from moment_base import SIGNEDWALL
    if SIGNEDWALL:
        from signed_wall_rows import rows as signed_rows
        for r in signed_rows(keys,SIGNEDWALL,xs):new(r)
    from moment_base import PAIR
    from moment_base import BOTH
    if BOTH:
        from both_ends import rows as ends_rows
        from moment_base import probes
        for r in ends_rows(keys,probes(branches[0][-1]),xs):new(r)
    if PAIR:
        from pair_rays import rows as pair_rows
        from moment_base import probes
        for r in pair_rows(keys,probes(branches[0][-1]),xs):new(r)
    if name.startswith(("a","m","w")):
        from rules import apex_rows
        for r in apex_rows(keys,branches[0][-1]):new(r)
    return keys,eq,R,pos
