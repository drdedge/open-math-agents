"""Homogeneous two-copy lift for the exact tie along a path edge."""
from basis import model,tri,nt,cleaner,dot
from moment_base import vector,dot as gram, sum_forms as add
def single(keys,ray,face,xs):
    K={v:k for k,v in enumerate(keys)}
    D=gram(ray,vector(face));out=[]
    for h in xs:
        if h==face:continue
        e=gram(ray,vector(h))
        H={K[face,0,0]:1};S={K[face,0,h+1]:1};T={K[face,h+1,h+1]:1}
        for comp in (False,True):
            E=add((3,D),(1,e)) if comp else add((1,D),(-1,e))
            M=add((4,H),(-1,S)) if comp else S
            Q=add((16,H),(-8,S),(1,T)) if comp else T
            EH,EM,DH,DM,DQ=dot(H,E),dot(M,E),dot(H,D),dot(M,D),dot(Q,D)
            out.extend([add((3,DM),(-1,EH)),add((2,DQ),(-1,EM)),add((6,DM),(1,EM),(-2,EH),(-2,DQ))])
            for u in range(5):
                for t in range(5):
                    out.append(add((8,DQ),(2,EM),(-2*u,EH),(-18*t,DM),(u*u+9*t*t,DH)))
    return out
def edge_model(j,name,edge):
    keys,eq0,rs0,pos0=model(j,name)
    n=len(keys)*45
    def shift(r,offset):return {k+offset:v for k,v in r.items()}
    eq=[*eq0,*[shift(r,n) for r in eq0]]
    rs=[*rs0,*[shift(r,n) for r in rs0]]
    pos=[*pos0,*[shift(r,len(keys)) for r in pos0]]
    i=edge
    assert 1<=i<=7
    difference=add((1,vector(i-1)),(-1,vector(i)))
    first=gram(vector(i+1),difference);second=gram(vector(i),difference)
    for k in range(len(keys)):
        eq.append(add((1,shift(first,45*k)),(1,shift(second,n+45*k))))
    for face in (i-1,i):
        xs=list(map(int,name.split('_')[0][1:]))
        ra=single(keys,vector(i+1),face,xs)
        rb=single(keys,vector(i),face,xs)
        rs.extend(cleaner(add((1,a),(1,shift(b,n)))) for a,b in zip(ra,rb,strict=True))
    return keys,eq,[dict(r) for r in sorted(set(tuple(sorted(r.items())) for r in rs if r))],pos
