"""Replay the certified full parameter range for the depth-five fork."""
from pathlib import Path
import sys,subprocess,tempfile
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[2]/'rotational-rings'))
from strips_driver import bounds
if not __debug__:
    raise RuntimeError('Enable assertions.')
table=''.join(f'{a} {b}\n' for a,b in map(bounds,range(721)))
with tempfile.TemporaryDirectory() as work:
    exe=Path(work)/'cover'
    subprocess.run(['c++','-O3','-std=c++17','-ftrapv',str(here/'verify.cpp'),'-o',str(exe)],check=True)
    cuts=[333333,350000,390000,405000,410000,415000,420000,421875]
    for low,high in zip(cuts,cuts[1:]):
        level=36
        subprocess.run([str(exe),str(level),str(low),str(high)],input=table,text=True,check=True)
