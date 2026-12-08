"""Check edge-only root-opposite exclusions using standard-library integer arithmetic."""
from pathlib import Path
from functools import cache
from fractions import Fraction as F
from itertools import product
from math import factorial
import sys,json,lzma
N=9
PAIRS=[(i,j) for j in range(N) for i in range(j+1)]
D=len(PAIRS)
E=[[int(k==i) for k in range(N)]for i in range(N)]
def col(i,j):return max(i,j)*(max(i,j)+1)//2+min(i,j)
def shape(p,mark=-1):
    def at(i):return (i==mark,tuple(sorted(at(j)for j,k in enumerate(p,1)if k==i)))
    return at(0)
def depths(p):
    ds=[0]
    for i,k in enumerate(p,1):
        assert type(k)==int and 0<=k<i
        ds.append(1+ds[k])
    return ds
def catalog():
    reps={}
    for p in product(*(range(i)for i in range(1,N))):reps.setdefault(shape(p),p)
    return sorted(reps.values(),key=lambda p:(max(depths(p)),p))
def sym(v,w):return [v[i]*w[j]+w[i]*v[j] for i,j in PAIRS]
def lin(a,v,b,w):return [a*x+b*y for x,y in zip(v,w,strict=True)]
def edge(p):return [sym(E[i],lin(1,E[k],-1,E[i]))for i,k in enumerate(p,1)]
def definite(V):
    m=[[V[col(i,j)]for i in range(N)]for j in range(N)];last=1
    for k in range(N):
        q=m[k][k]
        if q<=0:return False
        for i in range(k+1,N):
            for j in range(i,N):
                u,r=divmod(q*m[i][j]-m[i][k]*m[k][j],last)
                assert not r
                m[i][j]=m[j][i]=u
        last=q
    return True
def dual(fs,ws,factor=1):
    terms=[];used=set()
    for i,w in ws:
        assert type(i)==type(w)==int and 0<=i<len(fs) and i not in used and w>0
        terms.append((w,fs[i]));used.add(i)
    return [-factor*sum(w*f[t]for w,f in terms)for t in range(D)]
def gram(p,proof):
    ds=depths(p)
    def visit(n,fs,d):
        if n[0]=='L':
            assert definite(dual(fs,n[1]));return
        tag,w,ordered,branches=n
        assert tag=='R' and len(w)==len(branches)==N and all(type(k)==int for k in w) and type(ordered)==bool
        for j,ch in enumerate(branches):
            if ch=='depth':
                assert d==0 and w==E[0] and ds[j]<=3;continue
            if ch[0]=='S':
                assert d==0 and w==E[0] and 0<=ch[1]<j and shape(p,ch[1])==shape(p,j)
                continue
            row=sym(w,lin(-1,E[0],-3,E[j]))
            order=[sym(w,lin(1,E[k],-1,E[j]))for k in range(N)if k!=j] if ordered else []
            visit(ch,fs+[row]+order,d+1)
    visit(proof,edge(p),0)
def capped(p,z):
    fs=edge(p);angular=[(0,1),(1,8),(1,4),(347,1000),(27,64),(49,100),(54,100),(58,100)]
    for d,(c,b) in enumerate(angular,1):
        if d not in (1,2,3,5):assert cosine(F(180,d+1))[1]**(d+1)<F(c,b)
    for i in range(1,N):
        k=i
        for c,b in angular:
            k=p[k-1];fs.append(sym(E[k],lin(c,E[k],b,E[i])))
            if k==0:break
    ws,mults=z;assert len(ws)==17 and len(mults)==9*D+N
    M=[dual(fs,v,2)for v in ws];a=iter(mults)
    def e(terms,t):
        w=next(a);assert type(w)==int
        for off,z in terms:M[off][t]-=w*z*(1+(PAIRS[t][0]==PAIRS[t][1]))
    for k in range(1,N):
        for t in range(D):e([(0,-10),(k,27),(8+k,1)],t)
    for t in range(D):e([(0,-1)]+[(k,1)for k in range(1,N)],t)
    for i in range(N):
        w=next(a);assert type(w)==int
        for k in range(N):
            t=col(i,k);M[k][t]-=w*(1 if k==0 else 3)*(1+(i==k))
    assert next(a,None) is None and all(map(definite,M))

@cache
def cosine(angle):
    """Rational enclosure of cos(angle) for degrees between 0 and 180."""
    if angle>90:
        low,high=cosine(180-angle)
        return -high,-low
    if angle==90:return F(0),F(0)
    x=F(angle)*314159265/(180*10**8)
    s=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    e=x**22/factorial(22)+F(1,10**8)
    # Coarsen outward before the downstream products.
    q=10**8
    return F(max(0,(s-e)*q//1),q),F(min(q,-(-(s+e)*q//1)),q)

def tilt():
    def atan(q):
        s=sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(8))
        return s,s+F(1,17*q**17)
    al,au=atan(5);bl,bu=atan(239)
    assert F(314159265,10**8)<16*al-4*bu<=16*au-4*bl<F(314159266,10**8)
    alpha=F(9)
    c,s=cosine(alpha),cosine(90-alpha)
    sec=1/c[0];tanlo=s[0]/c[1]
    shallow=sec*cosine((180-alpha)/4)[1]**4
    highest=F(0)
    for k in range(1800):
        l=F(k,10);r=F(k+1,10)
        sinlo=min(cosine(abs(90-l))[0],cosine(abs(90-r))[0])
        factor=-cosine(r)[0]-tanlo*sinlo
        n=cosine(l/4)[1]**4
        one=n*max(0,factor,(factor+sec)/2)
        two=n*max(0,(3*factor+sec)/2)
        bound=max(shallow,(2*one+3*shallow)/5,(2*two+shallow)/5)
        highest=max(highest,bound)
    assert highest<F(1,3)
    return highest

def analytic(p,b):
    ds=depths(p)[1:]
    a,c,d=sorted((cosine(F(180,k+1))[1]**(k+1)for k in ds), reverse=True)[:3]
    return (10*a+10*c+7*d)/27 < F(1,3) or (max(ds)==5 and ds.count(4)==ds.count(5)==1 and b<F(1,3))
def verify_all():
    assert __debug__
    ts=catalog();assert len(ts)==286
    b=tilt();result={i for i,p in enumerate(ts)if analytic(p,b)}
    print('analytic',len(result))
    data=json.loads(lzma.decompress(Path(__file__).with_name('seeds.xz').read_bytes()))
    for i,p,z in data['gram']:
        assert 0<=i<286 and len(p)==8 and shape(ts[i])==shape(p) and i not in result
        gram(p,z);result.add(i)
    print('with Gram',len(result))
    for i,z in data['capped']:
        assert 0<=i<286 and i not in result
        capped(ts[i],z);result.add(i)
    print('total',len(result))
    return sorted(result)
if __name__=='__main__':print(json.dumps(verify_all()))
