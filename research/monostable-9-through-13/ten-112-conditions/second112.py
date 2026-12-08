from second_ray import *
from rankcov import added,original
import optimized
keys=['7869','7896','8679','8697','8769','8796','8967','8976']
def candidates(p,o,u):
    suffix=''.join(map(str,o));f=Path('order-ranges')/f'112-{suffix}.gz';j=o[0];fs=original(p,j)+added(p,o)
    old=optimized.shape_rows;optimized.shape_rows=lambda p,j:fs
    try:b=tighten(p,j,B.intervals(p,j),get(f))
    finally:optimized.shape_rows=old
    vals=[b[min(u,k),max(u,k)]for k in range(10)]
    mx=min(min(t[1]for t in vals),-max(t[0]for t in vals)/3)
    return [k for k in range(10)if vals[k][0]<=mx and k!=2 and k!=u]
