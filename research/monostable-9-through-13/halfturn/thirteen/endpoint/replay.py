"""Exact upper-endpoint exclusion for every thirteen-face half-turn tree."""
import subprocess,sys,tempfile
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from geometry import coefficients,F
if not __debug__:raise RuntimeError('Enable assertions for exact replay.')
D=F(48191,100000)
rows=coefficients(D)
print('Depth at least',D,'enclosure in units of 1/1024:',rows,flush=True)
with tempfile.TemporaryDirectory() as tmp:
    exe=Path(tmp)/'moments'
    subprocess.run(['c++','-O3','-std=c++17',str(HERE/'solid.cpp'),'-o',str(exe)],check=True)
    text=''.join(' '.join(map(str,row))+'\n' for row in rows)
    subprocess.run([str(exe)],input=text,text=True,check=True)
