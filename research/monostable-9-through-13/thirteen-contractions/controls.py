"""Rationalize selected mixtures and affine metrics and replay their equilibria."""
from intervals import *
def record(edge,t,L):
    fixed=tuple(p for i,p in enumerate(P) if i not in edge)
    planes=(*fixed,merge(edge,t))
    assert det(*L)!=0 and bounded(planes)
    _,c,_,_=poly(planes)
    h=[p[3]-dot(p[:3],c) for p in planes]
    assert min(h)>0
    linear=[tuple(dot(p[:3],col) for col in zip(*L)) for p in planes]
    margins=[max(h[i]*dot(u,v)/(h[j]*dot(u,u))-1 for j,v in enumerate(linear) if j!=i) for i,u in enumerate(linear)]
    assert not any(m==0 for m in margins)
    return dict(stable=[i for i,m in enumerate(margins) if m<0],second=str(sorted(margins)[1]))
if __name__=='__main__':
    path=Path(__file__).with_name('controls.json')
    if '--build' in sys.argv:
        from math import exp
        trials=json.loads(Path(__file__).with_name('optima.json').read_text())
        best=sorted((z for z in trials if z['mode']==0 and 0.001<z['x'][0]<.999),key=lambda z:-z['score'])
        seen=set();out=[]
        for z in best:
            edge=tuple(z['edge'])
            if edge in seen:continue
            t=F(z['x'][0]).limit_denominator(10000)
            p,q,r,s,u=z['x'][3:8]
            L=[[s,u,exp(q)],[1,0,0],[r,exp(p),0]]
            L=[[round(v*10**9) for v in row] for row in L]
            summary=record(edge,t,L);out.append(dict(edge=edge,t=str(t),L=L,**summary))
            seen.add(edge)
            if len(out)>=3:break
        path.write_text(json.dumps(out,separators=(',',':')))
    for row in json.loads(path.read_text()):
        z=record(row['edge'],F(row['t']),row['L'])
        assert row['stable']==z['stable'] and row['second']==z['second']
        print(row['edge'],row['t'],row['stable'])
