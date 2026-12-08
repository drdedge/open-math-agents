"""Verify unrestricted affine exclusion across the complete contraction."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from cover import DIR,edge,make,verify,F,json,lzma


def interval(path):
    m,n,p,q=map(int,path.stem.split('-')[1:])
    a,b=F(m,n),F(p,q)
    assert 0<=a<b<=1
    roots=json.loads(lzma.decompress(path.read_bytes()))
    assert set(roots)=={str(i) for i in range(13)}
    obj=make(edge,a,b)
    circuits=set()
    for r,tree in roots.items():
        verify(obj,int(r),tree,circuits)
    return a,b,len(circuits)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    files=list(DIR.glob('cover-*.xz'))
    if '--workers' in sys.argv:
        from multiprocessing import Pool
        with Pool(int(sys.argv[sys.argv.index('--workers')+1])) as pool:
            checked=sorted(pool.map(interval,files))
    else:
        checked=sorted(map(interval,files))
    end=F(0)
    for a,b,count in checked:
        assert a==end and count>0
        end=b
        print(f'[{a},{b}] all 13 roots excluded by {count} distinct circuit supports.',flush=True)
    assert end==1
    print(f'Full Reshetov edge {edge}: {len(checked)} closed intervals; '
          f'{13*len(checked)} interval/root cases; {sum(n for a,b,n in checked)} interval-specific circuit supports.')
