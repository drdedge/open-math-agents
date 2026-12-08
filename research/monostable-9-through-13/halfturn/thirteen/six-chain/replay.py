"""Check both possible locations of a lowest orbit on the six-link path."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / 'rotational-rings'))
from strips_driver import bounds
if not __debug__:
    raise RuntimeError('Enable assertions.')
table = ''.join(f'{a} {b}\n' for a,b in map(bounds,range(721)))
cases = [
    ('depth five', [], here.parent/'unequal-fork'/'verify.cpp', [(22,333333,395000,5),(32,395000,421875,5)]),
    ('depth six', [], here/'verify.cpp', [(27,333333,342000),(32,342000,344000),(32,344000,345000),
        (38,345000,345500),(43,345500,346000),(40,346000,346500)]),
    ('depth six, refined slices', ['-DFINE_SLICES'], here/'verify.cpp', [(43,346500,347000)]),
    ('depth six, allocated positive moment', ['-DFINE_SLICES','-DEXPANDED_BOTTOM'], here/'verify.cpp',
        [(43,347000,347500),(45,347500,347750),(44,347750,348000),(47,348000,348500),(47,348500,349000)]),
]
with TemporaryDirectory() as work:
    exe = Path(work)/'cover'
    for name,flags,source,ranges in cases:
        subprocess.run(['c++','-O3','-std=c++17','-ftrapv',*flags,str(source),'-o',str(exe)],check=True)
        print(name,flush=True)
        for args in ranges:
            subprocess.run([exe,*map(str,args)],input=table,text=True,check=True)
