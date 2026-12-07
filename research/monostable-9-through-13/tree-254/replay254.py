"""Check each support of tree 254 and terminate with failure on incomplete coverage."""
import sys, subprocess
import gzip, json
from pathlib import Path
ROOT = Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from replay import run
from capped_moment_replay import run as capped

def check():
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    ordinary=run(254)
    assert set(range(7))<=set(ordinary)
    code="""import sys,gzip,json
from pathlib import Path
p=Path(sys.argv[1]);sys.path.insert(0,str(p))
from dual_check import verify
from moment_base import TREES
assert TREES[254]==[0,0,1,2,3,5,6,7]
d=json.load(gzip.open(p/'dual-254-m012-8.json.gz'))
assert d['tree']==254 and d['j']==8 and not any(d.get(k) for k in ('phase','gphase','order','more','extra','both'))
verify(d)
"""
    subprocess.run([sys.executable,'-I','-B','-c',code,str(ROOT/'j8')],check=True)
    if not capped():
        return False
    print('Tree 254 verified on all nine root supports.')
    return True
if __name__=='__main__':
    sys.exit(0 if check() else 1)
