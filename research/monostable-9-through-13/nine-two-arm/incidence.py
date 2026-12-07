"""Additional nonnegative facet scalars for a primal minimum-z vertex."""
def factors(name,keys,add,var):
    factors=[]
    if '_i' not in name:return factors
    incident=[int(i) for i in name.split('_i')[1]]
    assert len(incident)>0 and len(set(incident))==len(incident) and 0 not in incident
    for k in incident:
        h=var(k,0,0);s=var(k,0,1);t=var(k,1,1)
        assert h and s and t
        factors.extend([add((7,s),(-9,h)),add((14,t),(-27,s))])
        # 8 Var >= (d-mean)^2 >= 2u(27/7 - mean)-u^2, u>=0.
        # Tangent 8 mean^2 at v/4, and take u=w/4.
        for v in range(4,17,2):
            for w in range(0,13,2):
                factors.append(add((896,t),((56*w-448*v),s),
                                   ((56*v*v+7*w*w-216*w),h)))
    return factors

def lowest_circuit(name):
    if '_i' not in name:return []
    values=[int(i) for i in name.split('_i')[1]]
    return values if len(values)==3 else []

def circuit(name,keys,K,add,pos,identities):
    from moment_base import ix
    support=lowest_circuit(name)
    if not support:return []
    mu=[{K['weight',i]:1} for i in support]
    lam={K['lambda']:1}
    pos.extend(mu)
    pos.extend((add((3,lam),(-1,{0:1})),add((347,{0:1}),(-1000,lam))))
    identities.append(add(*[(1,v) for v in mu],(-1,{0:1})))
    return [{45*K['weight',k]+ix(a,k):1 for k in support}|
            {45*K['lambda']+ix(a,0):1} for a in range(9)]

def complement(name,keys,add,var):
    if '_c' not in name:return []
    out=[];xs=[int(h)+1 for h in name.split('_')[0][1:]]
    assert {1,8,9}<=set(xs)
    for k in range(9):
        h=var(k,0,0)
        def v(i,j):return var(k,min(i,j),max(i,j))
        out.append(add((1552,h),(-388,v(0,1)),(-250,v(8,9))))
        # 4-s0 >= (250/97)(s7+s8-4) pointwise.
        A={0:1388,1:-97,8:-250,9:-250}
        f=add(*[(coef,v(0,i)) for i,coef in A.items()])
        out.append(f)
        for t in xs:
            prod=add(*[(coef,v(t,i)) for i,coef in A.items()])
            out.extend((prod,add((4,f),(-1,prod))))
    return out
