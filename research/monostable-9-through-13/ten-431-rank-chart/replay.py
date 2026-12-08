"""Certify a fixed affine basis for every physical realization of tree 431."""
from fractions import Fraction as F
from pathlib import Path
import subprocess
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"rotational-rings"))
from strips_driver import bounds
Q=10**6

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    subprocess.run([sys.executable,"-IB",here.parent/"ten-431-grouped-facets"/"replay.py"],check=True)
    leaf_cap=F(34657,100000)
    required=(9-20*leaf_cap)/7
    count=0
    for k in range(720):
        # Angle labels are in units of a quarter degree. The middle normal
        # lies two tree edges from the root and three angular steps from -a0,
        # including the final scalar projection.
        forward=F(bounds(F(k,2))[1],Q)**2
        tail=F(bounds(F(719-k,3))[1],Q)
        if tail<=0:
            continue
        norm=required/tail**3
        if norm>forward:
            continue
        count+=1
        sine=min(bounds(abs(360-k))[0],bounds(abs(359-k))[0])/F(Q)
        cosmag=max(abs(v) for j in (k,k+1) for v in bounds(j))/F(Q)
        assert 9*norm*norm*sine*sine > 1+norm*norm+2*norm*cosmag
    assert count>0
    gauge=F(101,125)
    length=F(17,80)
    assert F(3925,10000) > F(3,5)*gauge*gauge
    assert F(45,1000)<length*length
    assert gauge-3*length>F(4,24)
    assert 3*(1+24*length)<19
    print(f"{count} nonempty angular enclosures; in-plane symmetric hull inradius exceeds 1/3.")
    print("For each of the two midpoint charts, all |third coordinates| < 24 and the first two absolute coordinates sum to < 19.")

if __name__=="__main__":
    main()
