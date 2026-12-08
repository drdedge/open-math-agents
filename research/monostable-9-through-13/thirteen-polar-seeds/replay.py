from pathlib import Path
import json,sys
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D))
from integral import verify,dot,F
from math import isqrt
from collar import main as collars
def control():
    r=json.loads((D/'bistable.json').read_text());feet=r['feet'];c,t=verify(feet);assert t['faces']==13 and t['stable']==r['stable'] and t['vertices']==r['vertices']
    y=[tuple(F(x,dot(a,a)-dot(a,c)) for x in a) for a in feet];score=[]
    for i,a in enumerate(y):
        s=[]
        for j,b in enumerate(y):
            if i==j:continue
            v=tuple(x-z for x,z in zip(b,a));p=dot(a,v);q=p*p/(dot(v,v)*dot(a,a));k=isqrt(10**18*q.numerator//q.denominator)
            s.append((k if p>=0 else -k-1,j))
        score.append(list(max(s)))
    assert score==r['angular'];g=sorted(x for x,j in score);assert len(t['stable'])==2 and g[2]>0
    print('13 faces,',t['vertices'],'vertices; stable labels',t['stable'],'target and protected angular bins',g[1:3])
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    control();collars()
