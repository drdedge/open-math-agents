"""Certified branch search over the allowed affine metrics of a fixed polyhedron."""
import itertools
import math
import json
import argparse
from pathlib import Path
from affine import F, geom, dot, bil, primitive

def rows_for(ids, geometry=None):
    ns,hs,adj=geom(ids) if geometry is None else geometry
    rows={}
    faces=[]
    for i,n in enumerate(ns):
        face=[]
        for j in sorted(adj[i]):
            key=f'b{i}-{j}'
            rows[key]=primitive(bil(n,[hs[i]*v-hs[j]*u for u,v in zip(n,ns[j])]))
            rows['o'+key[1:]]=primitive([v*hs[i]**2-u*hs[j]**2 for u,v in zip(bil(n,n),bil(ns[j],ns[j]))])
            face.append(key)
        faces.append(face)
    # A unique stable root is the endpoint of a strict polar norm ascent
    # starting at every other facet. Include all global root comparisons.
    for i,n in enumerate(ns):
        for j,m in enumerate(ns):
            if i!=j:
                rows[f's{i}-{j}']=primitive(bil(n,[hs[j]*u-hs[i]*v for u,v in zip(n,m)]))
                rows[f'r{i}-{j}']=primitive([v*hs[i]**2-u*hs[j]**2 for u,v in zip(bil(n,n),bil(m,m))])
    dirs=[]
    for d in itertools.product(range(-1,2),repeat=3):
        if not any(d) or next(v for v in d if v)<0: continue
        key='d'+','.join(map(str,d))
        rows[key]=primitive(bil(d,d))
        dirs.append(key)
    return rows,faces,dirs

def det_int(arr):
    a=[list(r) for r in arr]
    s=1; prev=1; n=len(a)
    for k in range(n-1):
        if not a[k][k]:
            p=next((j for j in range(k+1,n) if a[j][k]),None)
            if p is None: return 0
            a[k],a[p]=a[p],a[k]; s=-s
        v=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                a[i][j]=(v*a[i][j]-a[i][k]*a[k][j])//prev
        prev=v
    return s*a[-1][-1] if n else 1

def impossible(rows):
    # If cofactors all have one sign and annihilate every coordinate,
    # the corresponding strict inequalities have a positive linear dependence.
    m=len(rows)
    if m<1 or m>7: return False
    for cols in itertools.combinations(range(6),m-1):
        sub=[[r[k] for k in cols] for r in rows]
        coeff=[(-1)**i*det_int(sub[:i]+sub[i+1:]) for i in range(m)]
        if not any(coeff): continue
        return (min(coeff)>=0 or max(coeff)<=0) and all(dot(coeff,col)==0 for col in zip(*rows))
    return False

class Search:
    def __init__(self,ids):
        self.ids=ids
        self.rows,self.faces,self.dirs=rows_for(ids)
        self.approx={}
        self.nodes=0
        self.cache=[]
        self.witness=None
    def numeric(self,key):
        import numpy as np
        if key not in self.approx:
            row=self.rows[key]
            scale=max(map(abs,row)) or 1
            self.approx[key]=np.array([x/scale for x in row])
        return self.approx[key]
    def prove(self,used,remaining):
        import numpy as np
        from scipy.optimize import linprog
        self.nodes+=1
        if used:
            succ={int(k[1:].split('-')[0]):int(k.split('-')[1]) for k in used}
            i=int(used[-1].split('-')[1])
            chain=[]
            while i in succ:
                if i in chain:
                    return {'cycle':chain[chain.index(i):]}
                chain.append(i)
                i=succ[i]
        allkeys=self.dirs+used+['o'+k[1:] for k in used]
        present=set(allkeys)
        for ks in self.cache:
            if ks<=present: return sorted(ks)
        R=np.array([self.numeric(key) for key in allkeys])
        a=np.column_stack((-R,np.ones(len(R))))
        res=linprog([0]*6+[-1],A_ub=a,b_ub=np.zeros(len(R)),bounds=[(-1,1)]*6+[(None,1)],method='highs-ds',options={'primal_feasibility_tolerance':1e-10,'dual_feasibility_tolerance':1e-10})
        if not res.success: raise RuntimeError(res.message)
        if res.x[-1]<1e-8:
            ks=[k for k,lg in zip(allkeys,res.ineqlin.marginals) if lg<-1e-13]
            if impossible([self.rows[k] for k in ks]):
                self.cache.append(set(ks)); return ks
        q=res.x[:6]
        M=np.array([[q[0],q[5],q[4]],[q[5],q[1],q[3]],[q[4],q[3],q[2]]])
        vals,vecs=np.linalg.eigh(M)
        if vals[0]<-1e-12:
            for scale in (8,32,128,512,2048,8192,32768,131072,524288,2097152):
                d=tuple(int(v) for v in np.rint(vecs[:,0]*scale))
                key='d'+','.join(map(str,d))
                if key not in self.rows and dot(bil(d,d),q)<-1e-8 and dot(bil(d,d),q)<-0.55*abs(vals[0])*dot(d,d):
                    self.rows[key]=primitive(bil(d,d))
                    self.dirs.append(key)
                    return self.prove(used,remaining)
        if not remaining:
            if res.x[-1]<1e-8:
                from refine import core
                ks=core(allkeys,self.rows)
                if ks and impossible([self.rows[k] for k in ks]):
                    self.cache.append(set(ks)); return ks
            self.witness=q.tolist()
            record=dict(ids=self.ids,keys=used,q=q.tolist(),eigen=vals.tolist(),margin=float(res.x[-1]))
            with Path(__file__).with_name('affine-candidates.jsonl').open('a') as out:
                out.write(json.dumps(record)+'\n')
            raise RuntimeError('unresolved; min eigenvalue and margin '+str((vals[0],res.x[-1])))
        i=min(remaining,key=lambda i:max(dot(self.numeric(k),q) for k in self.faces[i]))
        children=[]
        for key in self.faces[i]:
            children.append(self.prove(used+[key],remaining-{i}))
        return {'face':i,'children':children}

def verify(data, geometry=None):
    ids=data['ids'];rows,faces,dirs=rows_for(ids, geometry)
    checked=set()
    def rec(root,used,node):
        if isinstance(node,list):
            rr=[]
            for k in node:
                if k.startswith('d'):
                    d=tuple(map(int,k[1:].split(',')));assert len(d)==3 and any(d)
                    rr.append(primitive(bil(d,d)))
                elif k.startswith('s'):
                    i,j=map(int,k[1:].split('-'))
                    assert i==root and j!=i and 0<=j<len(ids)
                    rr.append(rows[k])
                elif k.startswith('r'):
                    i,j=map(int,k[1:].split('-'))
                    assert 0<=i<len(ids) and i!=j and j==root
                    rr.append(rows[k])
                else:
                    assert ('b'+k[1:]) in used and k[0] in 'bo';rr.append(rows[k])
            sig=tuple(sorted(node))
            if sig not in checked:
                assert impossible(rr)
                checked.add(sig)
        elif 'cycle' in node:
            cyc=node['cycle']
            assert len(cyc)>=2 and len(set(cyc))==len(cyc)
            assert all(f'b{i}-{j}' in used for i,j in zip(cyc,cyc[1:]+cyc[:1]))
        else:
            i=node['face']
            assert i!=root and 0<=i<len(ids) and len(node['children'])==len(faces[i])
            for k,c in zip(faces[i],node['children']): rec(root,used|{k},c)
    for key,tree in data['roots'].items():rec(int(key),set(),tree)
    return set(map(int,data['roots']))
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('drop',type=int);p.add_argument('--root',type=int);p.add_argument('--verify',action='store_true'); a=p.parse_args()
    ids=[i for i in range(14) if i!=a.drop]
    path=Path(__file__).with_name(f'drop-{a.drop}.json')
    data=json.loads(path.read_text()) if path.exists() else {'ids':ids,'roots':{}}
    if a.verify: print(verify(data));quit()
    search=Search(ids)
    for root in (range(len(ids)) if a.root is None else [a.root]):
        if str(root) in data['roots']: continue
        try: proof=search.prove([],set(range(len(ids)))-{root})
        except RuntimeError as e: print(a.drop,root,e,flush=True);continue
        data['roots'][str(root)]=proof
        assert root in verify({'ids':ids,'roots':{str(root):proof}})
        tmp=path.with_suffix('.tmp');tmp.write_text(json.dumps(data,separators=(',',':')));tmp.replace(path)
        print(a.drop,root,'excluded, cumulative nodes',search.nodes,flush=True)
