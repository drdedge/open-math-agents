"""Check a 13-face perturbation at its actual volume centroid with rational arithmetic."""
import json
from pathlib import Path
from verify_controls import F,verify,dot
def assess(p):
    _,c,vertices,result=verify(p)
    y=[tuple(F(x,dot(n,n)-dot(n,c)) for x in n)for n in p]
    margins=[max(dot(n,v)/dot(n,n)-1 for j,v in enumerate(y) if i!=j)for i,n in enumerate(y)]
    assert sorted(i for i,z in enumerate(margins) if z<0)==result['stable']
    return dict(facets=len(p),vertices=len(vertices),stable=result['stable'],second_gap_bin=(sorted(margins)[1]*10**9).__floor__(),min_strict_blocker_bin=(min(z for z in margins if z>0)*10**9).__floor__(),bin_width='1e-9')
if __name__=='__main__':
    source=Path(__file__).with_name('local_control.json')
    rec=json.loads(source.read_text())
    for label in ('origin','perturbed'):
        r=assess(rec[label]['feet'])
        assert r==rec[label]['verified']
        print(label,r,flush=True)
