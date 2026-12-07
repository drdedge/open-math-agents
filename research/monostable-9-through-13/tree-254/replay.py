"""Exact support-by-support replay for the 252-254 height-six tree dossier."""
import json,gzip,subprocess,os,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from gram_verify import verify_tree,BASIS,N,symmetric_form
from dual_check import verify
from moment_base import TREES
EXPECTED={252:[0,0,0,1,4,5,6,7],253:[0,0,1,1,3,5,6,7],254:[0,0,1,2,3,5,6,7]}
def run(k):
    tr=TREES[k]
    assert tr==EXPECTED[k]
    used=[]
    for j in range(9):
        if j<=5:
            f=ROOT/'gram-parts'/f'{k}-{j}.json.gz'
            cert=json.loads(gzip.decompress(f.read_bytes()))
            rr=[symmetric_form(BASIS[0],tuple(-x-3*y for x,y in zip(BASIS[0],BASIS[j])))]
            rr.extend(symmetric_form(BASIS[0],tuple(x-y for x,y in zip(BASIS[h],BASIS[j]))) for h in range(9) if h!=j)
            verify_tree(tr,cert,True,extra_forms=rr,mode='mixed');used.append(j)
            continue
        legacy=ROOT/'legacy'/f'dual-{k}-a01-{j}.json.gz'
        files=sorted(ROOT.glob(f'dual-{k}-*-{j}.json.gz'))
        if not (legacy.exists() or files):continue
        if legacy.exists():
            d=json.loads(gzip.decompress(legacy.read_bytes()))
            assert d['tree']==k and d['j']==j and not d.get('capped') and not d.get('extra') and not d.get('more')
            code="import sys;sys.path.insert(0,sys.argv[1]);from dual_check import verify;import gzip,json;verify(json.loads(gzip.open(sys.argv[2]).read()))"
            subprocess.run([sys.executable,'-I','-B','-c',code,str(legacy.parent),str(legacy)],check=True)
        else:
            d=json.loads(gzip.decompress(files[0].read_bytes()))
            assert d['tree']==k and d['j']==j and not d.get('capped') and not d.get('extra');verify(d)
        used.append(j)
    print('Tree',k,'exact supported minima',used,flush=True)
    return used
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Use Python without -O.')
    for k in map(int,sys.argv[1:] or EXPECTED):
        result=run(k)
        if '--require-all' in os.environ.get('HEIGHT6_OPTIONS',''):assert len(result)==9
