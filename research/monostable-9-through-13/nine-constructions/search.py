import json
from pathlib import Path
import numpy as np
from scipy.spatial import ConvexHull
from metric_opt import volume, optimize, metric
from exact import verify

ROOT=Path(__file__).resolve().parent
SEEDS=ROOT.parent/'nine-grams'
def candidates(xy,seed):
    rng=np.random.default_rng(seed)
    for j in range(80):
        if j%4==0:
            M=rng.normal(size=(2,2)); z=np.sum((xy@M)**2,axis=1)
            if j%8:z=-z
        else:z=rng.normal(size=9)
        z=z/max(abs(z))
        a=np.column_stack((xy,z))
        h=ConvexHull(a)
        if len(h.vertices)!=9:continue
        eq=h.equations
        lo=max(-eq[eq[:,2]<0,3]/eq[eq[:,2]<0,2]);hi=min(-eq[eq[:,2]>0,3]/eq[eq[:,2]>0,2])
        if hi-lo<.00001:continue
        a[:,2]-=lo+(hi-lo)*rng.uniform(.2,.8)
        if volume(a):yield a

def score(a,x):
    result=volume(a)
    if not result:return float('-inf'),None
    g,_,w=result
    p=a/(1-a@g)[:,None]@metric(x)[0]
    gram=p@p.T
    G=gram/np.diag(gram)[:,None]-1
    np.fill_diagonal(G,-np.inf)
    ds=G.max(1)
    return sorted(ds)[1],dict(centroid=g.tolist(),margins=ds.tolist(),facet_weights=w.tolist(),physical_planes=(a@metric(x)[0]).tolist())

def certify(c):
    a=np.array(c['physical_planes']);feet=a/np.sum(a*a,axis=1)[:,None]
    for scale in (10**7,10**9,10**12):
        p=[[round(z*scale) for z in row] for row in feet]
        try:r=verify(p)
        except (AssertionError,ZeroDivisionError):continue
        return dict(**r,integer_feet=p)
    return None

def run():
    docs=json.loads((ROOT/'source-planar.json').read_text())
    docs.append(json.loads((ROOT/'source-rank3.json').read_text()))
    best=[]
    done={}
    for cycle in range(4):
        for idx in [23,*range(23)]:
            d=docs[idx];v=np.array(d['points'],float);v/=v[0,0]
            if idx==23:
                zmax=max(abs(v[:,2]));v[:,2]/=zmax
                sets=[v]
            else:sets=candidates(v,129351+idx+cycle*2347)
            scored=[]
            for a in sets:
                x=np.array([0.,[-3.,-1.5,-4.5,-.2][cycle],0.,0.,0.])
                if idx==23 and cycle==0:x[1]=-11.99
                s,state=score(a,x)
                if state:scored.append((s,a.copy(),x))
            if not scored:
                print('no valid seed',idx,cycle,flush=True);continue
            s,a,x=max(scored,key=lambda e:e[0])
            for fixed in ([True] if cycle%2==0 else [False]):
                p=np.asarray(d['parents']) if fixed else None
                r,t,h=optimize(a,x,p,iterations=95)
                b=r.x[:27].reshape(9,3);xm=r.x[27:32];score1,state=score(b,xm)
                if state is None or score1<s:
                    b,xm=a,x;score1,state=score(b,xm)
                trial=dict(index=idx,cycle=cycle,score=float(score1),seedscore=float(s),chart=b.tolist(),metric=xm.tolist(),**state)
                done[str((idx,cycle))]=dict(score=score1,seed=s)
                if len(best)<6 or score1>best[-1]['score']:
                    best.append(trial);best.sort(key=lambda e:-e['score']);best=best[:6]
                    if score1>0:trial['exact']=certify(trial)
                    Path('best.json').write_text(json.dumps(best,separators=(',',':')))
                    if score1>0 and trial.get('exact') and len(trial['exact']['stable'])==1:return
                Path('scores.json').write_text(json.dumps(done,separators=(',',':')))
                print(cycle,idx,len(scored),round(s,8),round(score1,8),len([q for q in state['margins'] if q<0]),flush=True)
if __name__=='__main__':run()
