"""Replay all nine minimizing faces for the specified near-path blocker tree."""
import gzip,sys,json,subprocess
from pathlib import Path
from gram_base import N,BASIS,symmetric_form,verify_tree
here=Path(__file__).resolve().parent
cases={283:(0,1,2,3,4,5,5,6),282:(0,1,2,3,4,4,5,7)}
def run(case,partial=False):
    path=here/str(case);tree=cases[case];depth=[0]
    for p in tree:depth.append(depth[p]+1)
    assert all(depth[j]<=3 for j in range(4))
    # Four-angle cosine-product bound, documented in README, handles depths <=3.
    covered=set(range(4))
    j=8
    f=tuple(-a-3*b for a,b in zip(BASIS[0],BASIS[j]))
    extra=[symmetric_form(BASIS[0],f)]+[symmetric_form(BASIS[0],tuple(x-y for x,y in zip(BASIS[k],BASIS[j]))) for k in range(N) if k!=j]
    cert=json.loads(gzip.decompress((path/'gram-8.json.gz').read_bytes()))
    verify_tree(tree,cert,True,extra_forms=extra,mode='mixed')
    covered.add(8)
    for j in range(4,8):
        matches=sorted(path.glob(f'local-dual-*-{j}.json.gz'))
        if not matches:
            if partial:continue
            raise ValueError(f'missing {case} branch {j}')
        chosen=matches[0]
        d=json.loads(gzip.decompress(chosen.read_bytes()))
        assert d['j']==j and d['name'] in ('m012','m0123','m013','m01')
        subprocess.run([sys.executable,'-B',str(path/'dual_check.py'),str(chosen)],check=True,cwd=path)
        covered.add(j)
    print(case,'checked root support labels',sorted(covered),flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run with normal Python.')
    for k in [int(a) for a in sys.argv[1:] if a!='--partial']:run(k,'--partial' in sys.argv)
