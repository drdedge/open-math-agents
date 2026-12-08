"""Independently replay a six-angle integer cover of the upper axial range."""
from pathlib import Path
import subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'rotational-rings'))
from strips_driver import bounds,Q
if not __debug__:raise RuntimeError('Enable assertions.')
assert bounds(144)[1]**5*20<7*Q**5
assert 20*bounds(260)[1]*bounds(92)[1]**5<7*Q**6
table=''.join(f'{l} {h}\n' for l,h in map(bounds,range(721)))
divisions=[0,45,95,140,185,260]
with tempfile.TemporaryDirectory() as d:
    dest=Path(d)/'check'
    subprocess.run(['c++','-std=c++17','-O3',str(HERE/'check.cpp'),'-o',str(dest)],check=True)
    for l,h in zip(divisions,divisions[1:]):
        print(f'First increment in [{l}/4,{h}/4] degrees',flush=True)
        subprocess.run([dest,str(l),str(h),'350000','421875'],input=table,text=True,check=True)
