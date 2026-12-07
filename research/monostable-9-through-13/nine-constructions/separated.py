from search import *
from metric_sep import optimize
from scipy.sparse.csgraph import minimum_spanning_tree

def best_tree(p,root):
    gram=p@p.T
    rating=gram/np.diag(gram)[:,None]-1
    # Grow a rooted tree by admitting the strongest remaining outgoing edge.
    hit=[root];par={};n=len(p)
    while len(hit)<n:
        rows=[j for j in range(n) if j not in hit]
        i,j=np.unravel_index(np.argmax(rating[np.ix_(rows,hit)]),(len(rows),len(hit)))
        par[rows[i]]=hit[j]
        hit.append(rows[i])
    return hit,np.array([hit.index(par[j]) for j in hit[1:]])

if __name__=='__main__':
    docs=json.loads((ROOT/'source-planar.json').read_text())
    best=[];scores=[]
    for cycle in range(3):
        for idx,d in enumerate(docs):
            v=np.array(d['points'],float)/d['points'][0][0]
            x=np.array([0.,[-3.,-1.,-.5][cycle],0.,0.,0.])
            seeds=[]
            for a in candidates(v,18932+idx+389224*cycle):
                s,state=score(a,x);seeds.append((s,a,state))
            if not seeds:continue
            _,a,state=max(seeds,key=lambda e:e[0])
            p=a/(1-a@np.array(state['centroid']))[:,None]@metric(x)[0]
            root=np.argmin(state['margins']) if cycle!=2 else np.argmax(np.sum(p*p,axis=1))
            order,par=best_tree(p,int(root));a=a[order]
            if cycle==1:par=None
            r,t,h=optimize(a,x,par,iterations=160,sep=.035)
            b=r.x[:27].reshape(9,3);xm=r.x[27:32];s,state=score(b,xm)
            if not state:continue
            pp=b/(1-b@np.array(state['centroid']))[:,None]@metric(xm)[0]
            sep=min(np.linalg.norm(pp[j]-pp[k]) for j in range(9) for k in range(j))/np.linalg.norm(pp[0])
            if sep<.034:continue
            trial=dict(index=idx,cycle=cycle,score=float(s),sep=float(sep),chart=b.tolist(),metric=xm.tolist(),**state)
            scores.append([cycle,idx,s,sep])
            if len(best)<6 or s>best[-1]['score']:
                best.append(trial);best.sort(key=lambda e:-e['score']);best=best[:6]
                if s>0:trial['exact']=certify(trial)
                Path('sep-best.json').write_text(json.dumps(best,separators=(',',':')))
                if s>0 and trial.get('exact') and len(trial['exact']['stable'])==1:break
            Path('sep-scores.json').write_text(json.dumps(scores))
            print(cycle,idx,round(s,8),round(sep,8),sum(z<0 for z in state['margins']),flush=True)
