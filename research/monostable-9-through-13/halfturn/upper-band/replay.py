"""Compute certified quarter-degree cosine intervals and run the integer cover."""
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[1]/'rotational-rings'))
from strips_driver import bounds
if not __debug__:
    raise RuntimeError('Enable assertions for the trigonometric replay.')
table=''.join(f'{a} {b}\n' for a,b in map(bounds,range(721)))
with TemporaryDirectory() as work:
    exe=Path(work)/'verify'
    subprocess.run(['c++','-O3','-std=c++17','-ftrapv',str(here/'verify.cpp'),'-o',str(exe)],check=True)
    for mode in ("upper", "full", "shallow"):
        subprocess.run([str(exe),mode],input=table,text=True,check=True)
