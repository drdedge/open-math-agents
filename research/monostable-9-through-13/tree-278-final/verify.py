"""Exact verification of root-minimum branch 7 of nine-vertex tree 278."""
from pathlib import Path
import gzip,json,sys
sys.path.insert(0, str(Path(__file__).resolve().parent))
if not __debug__:
    raise RuntimeError("Enable assertions for exact replay.")
from dual_check import verify
from moment_base import TREES
from signed_wall_21_check import check
if __name__=='__main__':
    d=json.loads(gzip.decompress(Path(__file__).with_name('dual-278-m012-7.json.gz').read_bytes()))
    assert TREES[278]==[0,0,1,3,4,5,6,7] and (d['tree'],d['j'],d['name'])==(278,7,'m012')
    assert set(d)=={'tree','order','cubic','signedwall','signedblocks','gphase','phase','both','pair','extra','more','cut4','j','name','terms'}
    assert all(not d[k] for k in ('order','cubic','signedwall','gphase','phase','extra','more'))
    assert d['both'] is True and d['pair'] is True and d['signedblocks']==[2,5,6,7,8]
    assert check()
    verify(d)
    print('Verified unconditional root-minimum branch 7 of tree 278.')
