"""Bound the five consecutive horizontal direction changes on the half-turn path."""
from fractions import Fraction
from pathlib import Path
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'rotational-rings'))
from strips_driver import bounds

Q = 10**6
STEPS = 720


def products(cosine_limit, table):
    lower, upper = table.T
    k = np.arange(STEPS+1, dtype=np.int64)
    sin_lo = lower[abs(360-k)]
    sin_product_lo = sin_lo[:, None]*sin_lo[None, :] // Q
    free = upper[abs(k[:, None]-k[None, :])]
    restricted = free - (Q-cosine_limit)*sin_product_lo // Q
    transitions = (free.clip(min=0), restricted.clip(min=0))
    # The first and last factors join the two axial directions to the path.
    paths = {(): upper.clip(min=0)}
    for _ in range(5):
        paths = {(*flags, flag): ((previous[:, None]*edge + Q-1)//Q).max(axis=0)
                 for flags, previous in paths.items() for flag, edge in enumerate(transitions)}
    error = 58
    assert 3 * (Fraction(22,7)/STEPS)**2 < Fraction(error,Q)
    return {flags: int(((best*upper[::-1].clip(min=0) + Q-1)//Q).max()) + error
            for flags, best in paths.items()}


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    table = np.array([bounds(k) for k in range(STEPS+1)],dtype=np.int64)
    for count,limit in [(2,160000),(3,755000),(4,860000),(5,907000)]:
        caps = products(limit,table)
        worst = max(v for flags,v in caps.items() if sum(flags)==count)
        assert worst < 349000
        print(f'{count} or more changes with absolute cosine <= {limit}/{Q}: d <= {worst}/{Q}.')
    for directions, limit in [(3,750000),(4,755000),(5,860000),(6,907000)]:
        assert STEPS % directions == 0 and table[STEPS//directions,1] < limit
    print('Equal spacing exceeds the closest-pair bound for each of 3, 4, 5 and 6 directions.')
    central = products(735000,table)[0,0,1,0,0]
    assert central < 349000
    print(f'Third and fourth orbit directions with absolute cosine <= 735000/{Q}: d <= {central}/{Q}.')


if __name__ == '__main__':
    main()
