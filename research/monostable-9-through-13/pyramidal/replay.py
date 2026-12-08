"""Verify affine extrema and certify the one- or two-apex geometry of every input."""
import itertools,json,lzma,runpy,sys
from pathlib import Path
base=Path(__file__).resolve().parent
shared=base.parent/'ten-affine-controls'
sys.path.insert(0,str(shared))
from proof_core import balanced,det,verify
stable=runpy.run_path(str(shared/'replay.py'))['stable']
def plane(points):
    d=[[q-p for q,p in zip(row,points[0])] for row in points[1:]]
    assert all(det(*t)==0 for t in itertools.combinations(d,3))
def main():
    if not __debug__:raise RuntimeError('Enable assertions for replay.')
    metrics=json.loads((base/'metrics.json').read_text())
    cases={'single9':10,'single12':13,'double5':10,'double6':12}
    assert metrics.keys()==cases.keys()
    for name,count in cases.items():
        A=json.loads((base/(name+'.json')).read_text())
        assert len(A)==count
        if name.startswith('single'):
            assert all(row[2]==A[0][2]>0 for row in A[:-1]) and A[-1]==[0,0,-3*A[0][2]]
        else:
            n=len(A)//2;assert all(p[:2]==q[:2] and p[2]>0>q[2] and p[2]*A[n][2]==q[2]*A[0][2] for p,q in zip(A[:n],A[n:]))
            plane(A[:n]);plane(A[n:])
        G=balanced(A);data=json.loads(lzma.decompress((base/(name+'.xz')).read_bytes()))
        assert data['ids']==list(range(count)) and verify(data,G)==set(range(count))
        st=stable(G,metrics[name]['metric_factor']);assert st==metrics[name]['stable'] and len(st)==2
        print(name,count,'stable-label exclusions, attained labels',st,flush=True)
if __name__=='__main__':main()
