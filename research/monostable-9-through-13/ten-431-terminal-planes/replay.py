"""Exclude the root–parent planes for the tree-431 sibling difference."""
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import subprocess
import sys

root = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(root / "rotational-rings"))
from strips_driver import bounds

scale = 10**6
endpoint_cap = F(34657,100000)
weight_cap = F(10,27)
mass_gap = F(1,12) - 2*weight_cap*(endpoint_cap-F(1,4))
first = F(1,3)
second = (9-10*endpoint_cap)/17
third = (9-20*endpoint_cap)/7
apex_slack = 1+1/endpoint_cap
distance_squared = {"489":F(45,1000), "849":F(36,1000), "894":F(28,1000)}
endpoint_by_parent = {"489":{3:first,7:second}, "849":{3:second,7:first}, "894":{3:third,7:first}}

@cache
def inradius_squared(endpoint):
    values = []
    for index in range(1440):
        left = F(index,2)
        right = left+F(1,2)
        norm_upper = F(bounds(left/3)[1],scale)**3
        tail = F(bounds((720-right)/2)[1],scale)**2
        if tail <= 0:
            continue
        norm_lower = endpoint/tail
        if norm_lower > norm_upper:
            continue
        sine = F(min(bounds(abs(360-left))[0], bounds(abs(360-right))[0]),scale)
        cosmag = F(max(abs(value) for end in (left,right) for value in bounds(end)),scale)
        values.append(norm_lower**2*sine**2/(1+norm_lower**2+2*norm_lower*cosmag))
    return min(values)

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    subprocess.run([sys.executable, "-IB", root/"ten-431-grouped-facets/replay.py"], check=True)
    assert F(295,1000) <= third < endpoint_cap <= F(347,1000)
    for order, parents in endpoint_by_parent.items():
        for parent, endpoint in parents.items():
            parts = [(endpoint,endpoint_cap)]
            if (order,parent) == ("894",3):
                parts = [(endpoint,F(31,100)), (F(31,100),endpoint_cap)]
            count = 0
            for endpoint_low, endpoint_high in parts:
                radius_sq = inradius_squared(endpoint_low)
                for index in range(295,347):
                    low = max(F(index,1000),third)
                    high = min(F(index+1,1000),endpoint_cap)
                    if low > high:
                        continue
                    mass = weight_cap+mass_gap/(high-F(1,4))
                    if endpoint_high < endpoint_cap:
                        # Only the short-arm endpoint is split above.
                        mass = max(mass, (first-endpoint_high)/(endpoint_cap-endpoint_high))
                    base_gap = (7+low/endpoint_cap)/6-16/(9*apex_slack*mass)
                    assert base_gap > 0
                    gauge_sq = F(12,5)*base_gap**2/F(3,5)
                    length_sq = min(distance_squared[order], 4*(endpoint_cap-low))
                    assert radius_sq > F(1,36) and gauge_sq*radius_sq > F(21,20)*length_sq
                    count += 1
            assert count > 0
            print(f"{order}: normal {parent}, {count} boxes. Gauge exceeds projected Euclidean bound by a factor greater than sqrt(21/20).")
    assert F(20,21) < F(977,1000)**2
    assert F(101,125)*(1-F(977,1000)) > F(7,400)
    print("Both terminal parent planes excluded. Third coordinates have magnitude <400.")

if __name__ == "__main__":
    main()
