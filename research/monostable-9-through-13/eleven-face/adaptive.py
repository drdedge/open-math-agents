import ast,json
from pathlib import Path
from functools import cache
from verify import paths,trees,signature
from shortest import constraints

def labels(*pp):
    a=[()]
    for p in pp:
        for d in range(1,len(p)+1):
            if p[:d] not in a:a.append(p[:d])
    return a

def keyrows(par,checks,short=True):
    rows=[(t,p,t) for t,p in enumerate(par,1)]
    if short:rows.extend(constraints(par))
    return rows

def integer_matrix(par,checks,weights):
    n=len(par)+1
    rows=keyrows(par,checks)
    assert len(weights)==len(rows)+len(checks) and all(type(v)is int and v>=0 for v in weights)
    B=[[0]*n for _ in range(n)]
    def add(a,b,v):
        B[a][b]+=v
        B[b][a]+=v
    for (t,x,y),u in zip(rows,weights):
        add(t,x,-u)
        add(t,y,u)
    for (i,w,j),u in zip(checks,weights[len(rows):],strict=True):
        assert 0<=i<n and 0<=j<n and 0<len(w)<=n and all(type(t)is int for t in w)
        for t,c in enumerate(w):
            add(t,i,u*c)
            add(t,j,3*u*c)
    return B

def check_pd(B):
    prev=1
    for a in range(len(B)):
        piv=B[a][a]
        if piv<=0:return False
        for b in range(a+1,len(B)):
            for c in range(b,len(B)):
                x,r=divmod(piv*B[b][c]-B[a][b]*B[a][c],prev)
                assert r==0
                B[b][c]=B[c][b]=x
        prev=piv
    return True

def load2():
    db={}
    for name in ['weights.json','short_weights.json']:
        path=Path(name)
        if path.exists():
            for key,x in json.loads(path.read_text()).items():
                d,i,w=ast.literal_eval(key)
                db.setdefault(d,{}).setdefault((i,tuple(w)),set()).update(tuple(map(int,b.split(','))) for b in x)
    return db

def compact(w):
    w=list(w)
    while w and w[-1]==0:w.pop()
    return tuple(w)

def tests(n):
    for i in range(n):
        e=[0]*n;e[i]=1
        yield i,compact(e)
    for i in range(1,n):
        for z in [1,2,-1]:
            e=[0]*n;e[0]=1;e[i]=z
            yield 0,compact(e)
            if z==1:yield i,compact(e)

def solve3(db,tree,direct=None):
    pp=list(paths(tree))
    for p in pp:
        d=len(p)
        if d<=3:continue
        branches={signature(p,q) for q in pp}
        if direct and any(branches<=c for c in direct.get(d,{}).values()):continue
        two=db.get(d,{})
        if any(branches<=m for m in two.values()):continue
        poss=sorted(((len(branches-m),i,w,m) for (i,w),m in two.items()),key=lambda x:x[0])
        for _,i,w,m in poss[:3]:
            for q in pp:
                if signature(p,q) in m:continue
                a=labels(p,q)
                chk=((0,(1,),d),(i,compact(w),a.index(q)))
                atoms=[]
                for r in pp:
                    b=labels(p,q,r)
                    par=tuple(b.index(t[:-1]) for t in b[1:])
                    el=par,b.index(r)
                    if el not in atoms:atoms.append(el)
                for i3,w3 in tests(len(a)):
                    if all(certificate(par,chk+((i3,w3,r),)) for par,r in atoms):break
                else:break
            else:break
        else:return False
    return True

@cache
def certificate(par,checks):
    key=repr((par,checks))
    if key in leaves:return True
    if not generating:return False
    import numpy as np
    from solver import solve
    n=len(par)+1
    a=np.eye(n,dtype=int)
    def mat(u,v):return np.outer(u,v)+np.outer(v,u)
    fs=[mat(a[t],a[x]-a[y]) for t,x,y in keyrows(par,checks)]
    fs.extend(mat(-(np.array(w)@a[:len(w)]),a[i]+3*a[j]) for i,w,j in checks)
    ws,_=solve(fs,np.ones(len(fs)))
    if ws is None:return False
    for scale in [10000,10000000]:
        v=list(map(int,np.rint(scale*ws)))
        if check_pd(integer_matrix(par,checks,v)):
            leaves[key]=v
            return True
    return False

if __name__=='__main__':
    import sys
    generating='--generate' in sys.argv
    f=Path(__file__).with_name('adaptive_weights.json')
    leaves=json.loads(f.read_text()) if f.exists() else {}
    for key,v in leaves.items():
        par,checks=ast.literal_eval(key)
        assert check_pd(integer_matrix(par,checks,v))
    db=load2()
    from collections import Counter
    counts=Counter()
    excluded=[]
    from verify import verified_direct
    direct=None if generating else verified_direct()
    for ix,t in enumerate(trees(11)):
        h=max(map(len,paths(t)))
        if (not generating or h<=5) and solve3(db,t,direct):
            counts[h]+=1
            excluded.append(t)
        if generating and ix%80==0:
            f.write_text(json.dumps(leaves,separators=(',',':')))
            print(ix,dict(counts),len(leaves),flush=True)
    if generating:f.write_text(json.dumps(leaves,separators=(',',':')))
    print(sorted(counts.items()),flush=True)
    print("Excluded",sum(counts.values()),"of",len(trees(11)),"rooted eleven-vertex trees.")
