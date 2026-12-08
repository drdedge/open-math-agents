from edge_prefix import *
from second112 import keys,original,added,optimized
def candidates(p,o):
    j=o[0];key=''.join(map(str,o));fs=original(p,j)+added(p,o)
    old=optimized.shape_rows;optimized.shape_rows=lambda *_:fs
    try:b=tighten(p,j,B.intervals(p,j),get(Path('order-ranges')/f'112-{key}.gz'))
    finally:optimized.shape_rows=old
    rem=sorted(set(range(10))-set(o));mx=min(b[0,k][1]for k in rem)
    return [k for k in rem if k!=2 and b[0,k][0]<=mx]
