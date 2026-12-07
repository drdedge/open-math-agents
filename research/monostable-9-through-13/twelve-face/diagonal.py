"""Cover the open metric simplex by at least two stability regions, up to its walls."""
from audit import N,body,rows,Q,combinations
import json
from pathlib import Path

def cut(poly,h):
    out=[]
    p=poly[-1]
    def score(x): return h[2]+(h[0]-h[2])*x[0]+(h[1]-h[2])*x[1]
    a=score(p)
    for q in poly:
        b=score(q)
        if a*b<0:
            t=a/(a-b)
            out.append(tuple(x+t*(y-x) for x,y in zip(p,q)))
        if b>=0: out.append(q)
        p,a=q,b
    if len(out)<3: return []
    area=sum(x[0]*y[1]-x[1]*y[0] for x,y in zip(out,out[1:]+out[:1]))
    return out if area else []

def check(r):
    remaining=[([(Q(0),Q(0)),(Q(1),Q(0)),(Q(0),Q(1))],0)]
    for f in r.values():
        if any(not any(h) for h in f): continue
        updated=[]
        for p,n in remaining:
            for h in f:
                outside=cut(p,[-x for x in h])
                if outside: updated.append((outside,n))
                p=cut(p,h)
                if not p: break
            if p and n==0: updated.append((p,1))
        remaining=updated
    return [(tuple(sum(z)/len(p) for z in zip(*p)),n) for p,n in remaining]

def main():
    answers=[]
    for rem in combinations(range(14),2):
        k=[i for i in range(14) if i not in rem]
        c=body(k)
        missed=check(rows(k,c))
        answers.append(dict(deleted=rem,missed=[([str(x) for x in v],n) for v,n in missed]))
        if missed: print(rem,len(missed),flush=True)
    Path(__file__).with_name('diagonal.json').write_text(json.dumps(answers)+'\n')
    print('covered',sum(not a['missed'] for a in answers),'of',len(answers))
if __name__=='__main__': main()
