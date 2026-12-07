from moment_base import sum_forms as add,dot,vector,ix
def ray_rows(labels,j,caps=True):
    K={tuple(k):t for t,k in enumerate(labels)}
    def v(k,a,b):
        return {K[k,a,b]:1} if (k,a,b) in K else {}
    def product(c,r):return {45*k+t:x*y for k,x in c.items()for t,y in r.items()}
    out=[]
    root=vector(0)
    probes=[(root,0),({0:-1},j)]
    probes.extend((vector(i),i-1) for i in range(1,9))
    for ray,p in probes:
        d=dot(ray,vector(p))
        for h in range(9):
            if p==h or (p,0,h+1) not in K:continue
            m=v(p,0,0);s=v(p,0,h+1);q=v(p,h+1,h+1)
            e=dot(ray,vector(h))
            for comp in (False,True):
                point=add((3,d),(1,e)) if comp else add((1,d),(-1,e))
                first=add((4,m),(-1,s)) if comp else s
                second=add((16,m),(-8,s),(1,q)) if comp else q
                out.append(add((3,product(first,d)),(-1,product(m,point))))
                if q:
                    out.extend([add((6,product(first,d)),(1,product(first,point)),(-2,product(m,point)),(-2,product(second,d))),add((2,product(second,d)),(-1,product(first,point)))])
                    for u in range(5):
                        for t in range(5):
                            out.append(add((8,product(second,d)),(2,product(first,point)),(-2*u,product(m,point)),(-18*t,product(first,d)),(u*u+9*t*t,product(m,d))))
    # At v=-a0/D, covariance along a0 >= 1/(15 D^2). Tangent lower
    # bound at D = 1/3 is 1/D^2 >= 27-54D (convexity).
    # Thus T >= 12-18D. Multiply by X00, interpreting T*X00 as sum lifted entries.
    if any((k,1,1) in K for k in range(9)):
        row=add(*[(1,product(v(k,1,1),{ix(0,0):1}))for k in range(9)],(-12,{ix(0,0):1}),(-18,{ix(0,j):1}))
        out.append(row)
    return out


def apex_rows(labels,j):
    # Sigma >= vv^T/15 for every apex v of the primal body.
    # For v=ray/D, 3 D sum(T_l) >= 9 D + e^2/D >= (9-t^2)D + 2te.
    K={tuple(k):t for t,k in enumerate(labels)}
    rows=[]
    for ray,p in [(vector(0),0),({0:-1},j),*((vector(i),i-1) for i in range(1,9))]:
        d=dot(ray,vector(p))
        for h in range(9):
            z={K[k,h+1,h+1]:1 for k in range(9) if (k,h+1,h+1) in K}
            if not z:continue
            e=dot(ray,vector(h))
            td={45*k+i:v for k in z for i,v in d.items()}
            for t in range(-6,3): # tangent point t/2
                rows.append(add((12,td),(t*t-36,d),(-4*t,e)))
    return rows
