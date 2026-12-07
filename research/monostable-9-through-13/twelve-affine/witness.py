"""Attempt rational homogeneous polyhedron recovery from recorded floating metrics."""
from pathlib import Path
from fractions import Fraction as F
import json
from affine import geom, dot

def recover(rec):
    import mpmath as mp
    mp.mp.dps=100
    q=[mp.mpf(str(x)) for x in rec['q']]
    M=mp.matrix([[q[0],q[5],q[4]],[q[5],q[1],q[3]],[q[4],q[3],q[2]]])
    try:L=mp.cholesky(M)
    except ValueError:return None
    ids=rec['ids']
    normals,heights,_=geom(ids)
    for digits in [8,16,24,36,48,72]:
        den=10**digits
        mat=[[F(int(mp.nint(L[i,j]*den)),den) for j in range(3)] for i in range(3)]
        if any(mat[i][i]<=0 for i in range(3)):continue
        ns=[[dot(col,n) for col in zip(*mat)] for n in normals]
        signs=[]
        for i,n in enumerate(ns):
            signs.append(min(heights[j]*dot(n,n)-heights[i]*dot(n,v) for j,v in enumerate(ns) if i!=j))
        if all(signs) and sum(s>0 for s in signs)==1:
            return {'ids':ids,'transformed_normals':[[str(x) for x in n] for n in ns],'centroidal_offsets':[str(x) for x in heights],'stable_original_plane':ids[next(i for i,s in enumerate(signs) if s>0)]}
    return None

if __name__=='__main__':
    p=Path(__file__).with_name('affine-candidates.jsonl')
    for line in p.read_text().splitlines() if p.exists() else []:
        rec=recover(json.loads(line))
        if rec:
            Path(__file__).with_name('rational-witness.json').write_text(json.dumps(rec,indent=2)+'\n')
            print('Exact witness recovered.')
            break
    else: print('No certified witness among recorded candidates.')
