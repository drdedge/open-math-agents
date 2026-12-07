"""Generate certified cosine enclosures at one quarter degree and replay strip bounds."""
from fractions import Fraction as F
from math import factorial
from functools import cache
from pathlib import Path
import subprocess,tempfile
from certify import Q,cosine
@cache
def bounds(k):
    if k>360:
        lo,hi=bounds(720-k)
        return -hi,-lo
    x=F(k*314159265,720*10**8)
    v=sum((-1)**i*x**(2*i)/factorial(2*i) for i in range(11))
    e=x**22/factorial(22)+F(1,10**8)
    return max(0,int((v-e)*Q)-1),min(Q,int((v+e)*Q)+1)
if __name__=='__main__':
    for a in [15,55]:
        assert 3*cosine(a)[1]*cosine((180-a)//4)[1]**4<Q**5
    assert 20*cosine(36)[1]**5<7*Q**5
    table=''.join(f'{lo} {hi}\n' for lo,hi in map(bounds,range(721)))
    with tempfile.TemporaryDirectory() as d:
        exe=Path(d)/'verify'
        subprocess.run(['c++','-O3','-std=c++17',Path(__file__).with_name('strips_fast.cpp'),'-o',exe],check=True)
        subprocess.run([exe],input=table,text=True,check=True)
