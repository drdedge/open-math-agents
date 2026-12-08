from pathlib import Path
import sys,json
sys.path.insert(0,str(Path(__file__).resolve().parent))
from regions import RES,F,dot
from verify_near import verify,report
from math import lcm,isqrt
def metrics(pts):
    c,r=verify(pts);y=[tuple(F(q,dot(p,p)-dot(p,c)) for q in p) for p in pts]
    S=[]
    for i,a in enumerate(y):
        row=[]
        for j,b in enumerate(y):
            if j==i:continue
            d=tuple(x-z for x,z in zip(b,a));n=dot(d,a);q=n*n/(dot(d,d)*dot(a,a));s=isqrt(10**18*q.numerator//q.denominator)
            row.append((s if n>=0 else -s-1,j))
        S.append(max(row))
    return r,S
def main():
    if not __debug__:raise RuntimeError('Use Python without -O.')
    db=json.loads(Path(__file__).with_name('improved.json').read_text());d=db['drop'];a=RES[:d]+RES[d+1:];b=[F(1)]*13
    for i,s in zip(db['offsets'],db['ratios']):b[i]=F(s)
    D=lcm(*(s.denominator for s in b));v=[[int(x*s*D) for x in p] for p,s in zip(a,b)]
    r,V=metrics(v);base,B=metrics(a)
    assert r==db['result'] and base['stable']==db['control_stable']
    assert len(r['stable'])==2 and len(base['stable'])==2 and all(report(v,i)==z for i,z in zip(r['stable'],db['angular']))
    z=sorted(x for x,j in V);orig=sorted(x for x,j in B)
    assert z[1]>orig[1] and z[2]>0 and orig[1]==db['control_gap']
    print('true-centroid stable faces',r['stable'],'second angular blocker bins',orig[1],z[1],'remaining eleven blockers at least',z[2],'times 1e-9')
if __name__=='__main__':main()
