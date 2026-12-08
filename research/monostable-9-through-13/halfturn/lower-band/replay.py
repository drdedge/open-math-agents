"""Verify the entire small-axial-depth range for an eleven-face half-turn path."""
from pathlib import Path
import subprocess,sys,tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent.parent/'rotational-rings'))
from strips_driver import bounds,Q
if not __debug__:raise RuntimeError('Enable assertions.')
# Angles are in quarter-degrees. The final four equal angles for
# fixed angle a are (180-a)/4, hence their table index is 180-a.
for a in (15,55):
    assert 89*bounds(4*a)[1]*bounds(180-a)[1]**4<28*Q**5
table=''.join(f'{l} {h}\n' for l,h in map(bounds,range(721)))
with tempfile.TemporaryDirectory() as d:
    dest=Path(d)/'check'
    subprocess.run(['c++','-std=c++17','-O3',str(HERE/'check.cpp'),'-o',str(dest)],check=True)
    subprocess.run([dest],input=table,text=True,check=True)
