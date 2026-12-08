"""Uniform lower axial endpoints for the remaining half-turn trees of thirteen facets."""
from pathlib import Path
from fractions import Fraction as F
import sys,subprocess,tempfile
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from moment import prove
sys.path.insert(0,str(HERE.parent.parent.parent/'rotational-rings'))
from strips_driver import bounds,Q
if not __debug__:raise RuntimeError('Enable assertions.')
table=list(map(bounds,range(721)))
raw=''.join(f'{l} {h}\n' for l,h in table)
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'width'
    subprocess.run(['c++','-O3','-std=c++17',str(HERE/'width.cpp'),'-o',str(exe)],check=True)
    for path,depth,D in [(6,6,F(417,1250)),(5,5,F(169,500)),(5,6,F(167,500))]:
        out=subprocess.run([str(exe),str(path)],input=raw,check=True,text=True,stdout=subprocess.PIPE)
        w=list(map(int,out.stdout.split()));assert len(w)==40
        delta=prove(table,w,D,depth)
        assert delta>0
        print(f'path length ≤{path}, maximum depth ≤{depth}: excluded 1/3 ≤ d ≤ {D}; strict excess > {delta.numerator*10**8//delta.denominator}/10^8',flush=True)
