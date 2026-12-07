"""Necessary volume moment bounds for the nonnegative affine slacks."""
def scalar_caps(keys,slacks):
    from moment_base import sum_forms
    K={key:index for index,key in enumerate(keys)}
    base={0:1};out=[]
    def block(key):
        return {K[key]:1} if key in K else {}
    for i in slacks:
        for k in range(9):
            if i!=k:out.append(sum_forms((6,base),(-5,block((k,0,i+1)))))
    for i in slacks:
        for j in slacks:
            if i>=j:continue
            total=sum_forms(*[(1,block((k,i+1,j+1))) for k in range(9)])
            out.append(sum_forms((3,total),(-4,base)))
    return out

def cross_ray_rows(keys,slacks,rays):
    """Triangle moments give 4 E(fg) >= f(v) E(g) + g(v) E(f)."""
    from itertools import combinations,product
    from moment_base import sum_forms as add, dot, vector
    K={key:index for index,key in enumerate(keys)}
    def block(key):
        return {K[key]:1} if key in K else {}
    def lift(h,F):
        return {45*k+i:v*w for k,v in h.items() for i,w in F.items()}
    out=[]
    for ray,k in rays:
        D=dot(ray,vector(k));H=block((k,0,0))
        for i,j in combinations(slacks,2):
            si=block((k,0,i+1));sj=block((k,0,j+1));mix=block((k,i+1,j+1))
            for ci,cj in product((False,True),repeat=2):
                a,b=(4,-1) if ci else (0,1)
                c,d=(4,-1) if cj else (0,1)
                f=add((a,H),(b,si));g=add((c,H),(d,sj))
                df=add((a+b,D),(-b,dot(ray,vector(i))))
                dg=add((c+d,D),(-d,dot(ray,vector(j))))
                fg=add((a*c,H),(b*c,si),(a*d,sj),(b*d,mix))
                out.append(add((4,lift(fg,D)),(-1,lift(f,dg)),(-1,lift(g,df))))
    return out

def residual_upper20(coefficients,keys):
    """Twenty times a rigorous bound on the residual pairing with physical moments."""
    upper=20*coefficients[0]
    for t,c in enumerate(coefficients[1:],1):
        key=keys[t//45]
        if len(key)==1:
            bound=20
        elif key[1:]==(0,0):
            bound=15
        elif key[1]==0:
            bound=24
        else:
            bound=96
        upper+=bound*abs(c)
    return upper
