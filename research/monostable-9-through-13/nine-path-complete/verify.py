"""Verify all possible root support minimizers of the nine-vertex path."""
from pathlib import Path
import gzip,json
from dual_check import verify
directory=Path(__file__).resolve().parent
cover=[('f012',0),('f012',1),('f012',2),('f012',3),('f012',4),('m012',5),('m0123',6),('f0123',7),('f012',8)]
for name,j in cover:
    prefix='local-' if j in (5,6,7) else ''
    file=directory/f'{prefix}dual-{name}-{j}.json.gz'
    data=json.loads(gzip.decompress(file.read_bytes()))
    assert data['name']==name and data['j']==j
    verify(data)
print('All nine root minimizers excluded for the nine-vertex path.')
