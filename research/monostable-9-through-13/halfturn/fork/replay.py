"""Replay three exact branch-and-bound tests with the common quarter-degree table."""
from pathlib import Path
import subprocess
import sys
import tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'rotational-rings'))
from strips_driver import bounds, cosine, Q
if not __debug__:raise RuntimeError('Enable assertions.')
for angle in (15,55):
    assert 3*cosine(angle)[1]*cosine((180-angle)//4)[1]**4<Q**5
assert 20*cosine(36)[1]**5<7*Q**5
table=''.join(f'{lo} {hi}\n' for lo,hi in map(bounds,range(721)))
with tempfile.TemporaryDirectory() as tmp:
    for source in ('strips_fast.cpp','branch-five.cpp','shallow-five.cpp'):
        dest=Path(tmp)/'check'
        subprocess.run(['c++','-std=c++17','-O3',str(HERE/source),'-o',str(dest)],check=True)
        print(source,flush=True)
        subprocess.run([dest],input=table,text=True,check=True)
