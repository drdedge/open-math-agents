"""Exact two-pole path bounds on the ratio of the middle to least variance."""
from fractions import Fraction as F
from functools import lru_cache
from math import isqrt

SCALE = 1_000_000


def ceil(x):
    return -(-x.numerator // x.denominator)


def upper_sqrt(x):
    scaled = x * SCALE**2
    floor = isqrt(scaled.numerator // scaled.denominator)
    return F(floor + (floor**2 < scaled), SCALE)


def angles(cells):
    # tan(theta/2) from 0 to 1, then reflect the quarter-circle at its endpoint.
    quarter = [(F(cells**2-j**2, cells**2+j**2), F(2*cells*j, cells**2+j**2))
               for j in range(cells+1)]
    return quarter + [(-c, s) for c, s in reversed(quarter[:-1])]


def transitions(nodes):
    result = []
    for i in range(len(nodes)-1):
        row = []
        for j in range(len(nodes)-1):
            if i == j:
                row.append(SCALE)
            else:
                u, v = nodes[min(i, j)+1], nodes[max(i, j)]
                row.append(max(0, ceil(SCALE * (u[0]*v[0]+u[1]*v[1]))))
        result.append(row)
    return result


def split_supports(bins):
    # Normalized positive and negative primal axial support magnitudes a,b obey
    # 3a^2-2ab+3b^2 <= 8/3. Sort them with a<=b. If a<=1/3, (1/3,1)
    # dominates the pair. Otherwise the boundary b_max decreases from 1.
    end = upper_sqrt(F(2, 3))
    ticks = [F(1, 3)+(end-F(1, 3))*i/bins for i in range(bins+1)]
    return [(hi, (lo+upper_sqrt(8-8*lo**2))/3) for lo, hi in zip(ticks, ticks[1:])]


def verify(k, arms, nodes, kernel, supports):
    # The inverse folded radius t is at least sqrt(1+(k-1)sin(theta)^2)/3.
    # Enforce that bound by comparing integer squares to its exact value.
    lower = []
    for left, right in zip(nodes, nodes[1:]):
        s = min(left[1], right[1])
        square = (1+(k-1)*s*s)*SCALE**2/9
        floor = isqrt(square.numerator // square.denominator)
        lower.append(floor + (floor*floor < square))

    @lru_cache(None)
    def reach(support):
        # Every starting vertex can be chosen with x >= 1/support. Thus
        # t <= support*cos(theta). Upper bounds are rounded out at each step.
        first = [ceil(SCALE * support*c) for c, _ in nodes[:-1]]
        rows = [[v if v >= low else 0 for v, low in zip(first, lower)]]
        for _ in range(max(arms)):
            prev = rows[-1]
            active = [(i, v) for i, v in enumerate(prev) if v]
            upper = [max((v*row[i] for i,v in active), default=0) for row in kernel]
            new = [(v+SCALE-1)//SCALE for v in upper]
            rows.append([v if v >= low else 0 for v, low in zip(new, lower)])
        return rows

    # Each arm may be the one from the smaller-support side. Shorter paths
    # are included because a vertex can be repeated at zero angular cost.
    for small, large in supports:
        a, b = reach(small), reach(large)
        for m, n in {arms, arms[::-1]}:
            assert not any(x and y for x, y in zip(a[m], reversed(b[n]))), (k, arms, small, m, n)


def main():
    nodes = angles(256)
    kernel = transitions(nodes)
    supports = split_supports(32)
    for k, arms in [(F(5), (2,5)), (F(23,4), (1,6)), (F(25,4), (0,7))]:
        verify(k, arms, nodes, kernel, supports)
        print(f'Height {max(arms)} requires lambda2/lambda1 < {k}', flush=True)


if __name__ == '__main__':
    main()
