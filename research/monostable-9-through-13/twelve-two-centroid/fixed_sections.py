"""Section constraints localize individual planar weak witnesses, allowing arbitrary perpendicular coordinates."""
from pathlib import Path
from fractions import Fraction as F
import json
from shared_witness import canonical
from mass_arc import pointset as pts
from sections import rows,exact_check
R=Path(__file__).resolve().parent
def generate_points():
    targets=json.loads((R/'targets.json').read_text());ext=json.loads((R/'shared-witnesses.json').read_text());seeds=json.loads((R/'ten-seeds.json').read_text())
    arcs=json.loads((R/'arc-shared.json').read_text())
    for k,t in targets.items():
        if k in arcs:yield k,pts(t,arcs[k][0]);continue
        if k not in ext:continue
        seed,removed=ext[k];u,raw,_=seeds[seed];sv=[tuple(map(F,x)) for x in raw]
        _,opt=canonical(u,set(range(10)));_,act=canonical(t,set(range(12))-set(removed))
        m=dict(zip(act,opt))
        yield k,[sv[m[i]] if i in m else (F(0),F(0)) for i in range(12)]
def solve(V,labs):
    from scipy.optimize import linprog
    from scipy.sparse import coo_matrix
    n,rs=rows(V,labs,2);b=[];row=[];col=[];val=[]
    for j,(d,t) in enumerate(rs):
        for i,z in d.items():row.append(j);col.append(i);val.append(float(-z))
        row.append(j);col.append(n);val.append(-1);b.append(-float(t))
    A=coo_matrix((val,(row,col)),shape=(len(b),n+1)).tocsc()
    sol=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs')
    assert sol.success
    if sol.fun>1e-8:
        proof=[(j,round(-z*10**10)) for j,z in enumerate(sol.ineqlin.marginals) if round(-z*10**10)>0]
        exact_check(V,labs,2,proof);return proof
def main():
    out={}
    for k,V in generate_points():
        for ls in ([0],list(range(12))):
            w=solve(V,ls)
            if w:
                out[k]=[ls,w];break
        print(k,len(out),flush=True)
    (R/'section-duals.json').write_text(json.dumps(out,separators=(',',':')))
if __name__=='__main__':main()
