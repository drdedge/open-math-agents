"""Certified arbitrary-multiplicity projection collars, without height bounds."""
from max_duplicate import *
def snapped_rows(key,delta):
    v,W=geom(key)
    # At a perturbed pair attaining maximum projected determinant at the center,
    # make both heights zero by a shear, then normalize the maximum height to one.
    # The absolute determinant loses at most e times the sum of nominal coordinates + 2e².
    e=delta
    detlower=max(abs(a[0]*b[1]-a[1]*b[0])-e*sum(map(abs,(*a,*b)))-2*e*e for a,b in combinations(v,2))
    M2=max((abs(x)+e)**2+(abs(y)+e)**2+1 for x,y in v)
    # h_D(u) >= max_i |a_i.u|/3. Expand unit u in the dual basis of the three chosen generators.
    r=detlower/(9*M2);assert r>0
    eps=2*e/r;assert eps<1
    a=1/(1+eps);b=1/(1-eps)
    eta=3*b*(1+eps)*((b/a)**3-1)
    assert eta<1
    n,rows=model(key,[100]*10,list(range(10)))
    pos=2+4+10
    for h in range(10):
        for j in (pos,pos+1):
            d,t=rows[j];rows[j]=d,t-4*eta/3
        pos+=6
        for k in range(10):
            pos+=1 # harmless individual cap at least 990/27
            d,t=rows[pos];d[k]+=4*eta;pos+=1
            if W[k][h]:
                pos+=1
                d,t=rows[pos];d[k]+=8*eta;pos+=1
    assert pos+n==len(rows)
    return n,rows,eta
def gap(key,delta,w):
    n,rows,eta=snapped_rows(key,delta);a=[F(0)]*n;b=F(0)
    for i,z in w:
        assert type(i)==int and 0<=i<len(rows) and type(z)==int and z>0
        d,t=rows[i];b+=z*t
        for j,c in d.items():a[j]+=z*c
    return (b-sum(max(x,0) for x in a[:10])-(1+4*eta/3)*sum(max(x,0) for x in a[10:]))/sum(z for _,z in w),eta
def main():
    if not __debug__:raise RuntimeError('Run without -O.')
    db={}
    for f in sorted((P/'caps').glob('full-*.json')):
        key=f.stem.split('-')[1];m,w=json.loads(f.read_text());assert m==100
        for e in [F(x,10**i) for i in range(4,10) for x in (5,2,1)]:
            q,eta=gap(key,e,w)
            if q>0:break
        assert q>0;print(key,'radius',e,'slack-mean error',float(eta),'normalized gap',float(q));db[key]=str(e)
    assert len(db)==9
if __name__=='__main__':main()
