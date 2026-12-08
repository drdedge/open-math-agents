"""Exact feasibility of all reported capped source columns on the same planar Gram."""
import gzip,json,sys
from pathlib import Path
R=Path(__file__).resolve().parent
sys.path.insert(0,str(R))
from twoarc import pts,verify,det
from fractions import Fraction as F
def check():
    ts=json.loads((R/'targets.json').read_text());data=json.loads((R/'twoarc-witnesses.json').read_text())
    source=json.loads((R/'twoarc-sources.json').read_text());full=[]
    for file in ['all-arc-extra.json','collapsed-arc-extra.json','long-arc-full.json','template-full.json']:
        q=R/file
        if not q.exists():continue
        for k,record in json.loads(q.read_text()).items():
            assert k not in data
            data[k]=record['spec']
            for i,tri in record['columns'].items():source[f'{k}/{i}']=tri
    for key,spec in data.items():
        tree=ts[key];verify(tree,spec)
        v=pts(tree,spec);covered={0}
        for i in range(1,11):
            q=source.get(f'{key}/{i}')
            if q is None:continue
            u=[]
            for a,b,c in q:
                assert len({a,b,c})==3 and i not in (a,b,c) and all(type(k)is int and 0<=k<len(v) for k in (a,b,c))
                u.append(tuple((10*v[a][j]+10*v[b][j]+7*v[c][j])/27 for j in (0,1)))
            A,B,C=u
            sub=lambda a,b:tuple(x-y for x,y in zip(a,b))
            aa,bb,xx=sub(A,C),sub(B,C),sub(tuple(-s/3 for s in v[i]),C);dd=det(aa,bb)
            assert dd;l,m=det(xx,bb)/dd,det(aa,xx)/dd
            assert min(l,m,1-l-m)>=0 and all(l*A[j]+m*B[j]+(1-l-m)*C[j]==-v[i][j]/3 for j in (0,1))
            covered.add(i)
        if len(covered)==11:full.append(int(key))
    return sorted(full)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O.')
    q=check();print('All 11 source columns simultaneously feasible:',len(q),q)
