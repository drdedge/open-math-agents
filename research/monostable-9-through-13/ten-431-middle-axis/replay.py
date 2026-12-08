"""Enclose the middle covariance eigenvalue for a four-edge extremal path."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import subprocess
import sys

CAP = F(3, 5)
DEPTH_CAP = F(34657, 100000)
MIDDLE = F(53, 25)
GRID = 10**7


def sqrt_upper(x):
    """Round sqrt(x) upwards to the next grid point."""
    return F(1 + isqrt(x.numerator * GRID**2 // x.denominator), GRID)


def cos_angle(u):
    return 3 * u - 4 * u**3


def check_grouped_consequences():
    grouped = Path(__file__).resolve().parent.parent / "ten-431-grouped-facets" / "replay.py"
    subprocess.run([sys.executable, "-IB", str(grouped)], check=True)
    L = 1/(15*DEPTH_CAP**2)
    for order, sep, ratio, alignment, share in [
        ("489",45,411,77,756), ("849",36,514,68,805), ("894",28,661,59,848)
    ]:
        distance = F(sep,1000)
        variance = F(3925,10000)
        leading = variance/distance
        assert leading/MIDDLE > F(ratio,100)
        assert leading*(CAP-L)/((leading-L)**2+L*(CAP-L)) < F(alignment,1000)**2
        assert 1-MIDDLE*distance/variance > F(share,1000)
        print(f"{order}: leading/middle > {F(ratio,100)}; axial component < {F(alignment,1000)};"
              f" leading share of sibling difference variance > {F(share,1000)}.")


def middle_bound():
    count = 0
    # u=cos((pi-alpha)/3) lies in [1/2,1].
    for i in range(2500, 5000):
        a, b = F(i, 5000), F(i + 1, 5000)
        c, C = cos_angle(b), cos_angle(a)
        # d <= n u^3 <= (1+cos(alpha)) u^3 / 2.
        d_max = min(DEPTH_CAP, (1+C)*b**3/2)
        if d_max < F(1, 3):
            continue
        abs_cos = max(abs(c), abs(C))
        sin_sq = 1 - abs_cos**2
        assert sin_sq > 0
        for j in range(68):
            lo = F(1,3) + F(j,5000)
            if lo > d_max:
                break
            hi = min(d_max, lo + F(1,5000))
            L = 1/(15*hi**2)
            # ||b|| >= lo / b^3, with b here the interval's upper endpoint.
            inv_norm = b**3/lo
            sin_bound = (sqrt_upper(CAP)*inv_norm
                         + abs_cos*sqrt_upper(CAP-L))**2 / sin_sq
            # The 2x2 compression is dominated in quadratic form on
            # absolute coordinate values by [[CAP,r],[r,sin_bound]].
            assert sin_bound < MIDDLE
            assert (MIDDLE-CAP)*(MIDDLE-sin_bound) > (CAP-L)*sin_bound, (i,j)
            count += 1
    assert F(1,3) + F(68,5000) >= DEPTH_CAP
    assert count
    print(f"{count} feasible angle/depth cells checked. Middle eigenvalue < {MIDDLE}.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    middle_bound()
    check_grouped_consequences()
