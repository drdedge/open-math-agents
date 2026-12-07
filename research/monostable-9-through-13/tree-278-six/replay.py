"""Verify the support-6 exclusion with rational point-range and moment bounds."""
import gzip,json,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from dual_check import verify
from moment_base import TREES
if not __debug__:raise RuntimeError('Enable Python assertions.')
assert TREES[278]==[0,0,1,3,4,5,6,7]
d=json.loads(gzip.decompress((HERE/'dual-278-m0124_box-6.json.gz').read_bytes()))
assert d['tree']==278 and d['j']==6 and d['name']=='m0124_box'
verify(d)
print('Tree 278 support 6 excluded.')
