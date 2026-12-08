"""Verify the three-direction angular exclusion on the thirteen-face half-turn path."""
from concurrent.futures import ThreadPoolExecutor
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

import numpy as np

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent / 'direction-partitions'
sys.path.insert(0, str(PRIOR))
from replay import partitions
sys.path.insert(0, str(HERE.parents[2] / 'rotational-rings'))
from strips_driver import bounds

Q = 10**6


def path_bounds(cos_limit, table):
    """Upper bounds for d by the five consecutive class-change flags."""
    lower_cos, upper_cos = np.array(table, dtype=np.int64).T
    left = np.arange(720, dtype=np.int64)
    sin_min = np.minimum(lower_cos[abs(360-left)], lower_cos[abs(359-left)])
    gap = np.maximum(0, abs(left[:, None] - left[None, :]) - 1)
    cos_bound = upper_cos[gap]
    sin_product = sin_min[:, None] * sin_min[None, :] // Q
    penalty = (Q-cos_limit) * sin_product // Q
    edge = (cos_bound.clip(0), (cos_bound - penalty).clip(0))
    prefixes = {(): upper_cos[left].clip(0)}
    for _ in range(5):
        prefixes = {(*flags, flag): ((ub[:, None]*cost + Q-1)//Q).max(axis=0)
                    for flags, ub in prefixes.items() for flag, cost in enumerate(edge)}
    return {flags: int(((ub*upper_cos[719-left].clip(0) + Q-1)//Q).max())
            for flags, ub in prefixes.items()}


def main(workers):
    assert __debug__ and workers >= 1
    # These 30 prior certificates apply regardless of class angles.
    prior_log = subprocess.check_output([sys.executable, '-IB', PRIOR/'replay.py', str(workers)],
                                         text=True)
    assert '3 distinct directions: 46 of 90 partitions excluded.' in prior_log
    prior = json.loads((PRIOR/'covers.json').read_text())
    all_three = {p for p in partitions(0, []) if len(p) == 3}
    covered = {p for p in all_three if any(all(any(m & s == m for s in p) for m in fine)
                                           for fine, depth in prior)}
    assert len(all_three) == 90 and len(covered) == 46
    table = [bounds(k) for k in range(721)]
    table_text = ''.join(f'{lo} {hi}\n' for lo, hi in table)
    paths = path_bounds(800000, table)
    assert len(paths) == 32
    remaining = []
    for p in sorted(all_three - covered):
        changes = tuple(not any(m & (3<<i) == (3<<i) for m in p) for i in range(5))
        if paths[changes] > 349000:
            remaining.append(p)
    exceptional = (15, 16, 32)
    assert remaining == [(2,28,33), (2,29,32), (3,28,32), (7,24,32),
                         (14,16,33), (14,17,32), exceptional]
    print(f'Angle-independent partitions: {len(covered)}; further path exclusions: {44-len(remaining)}.')
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'separated'
        subprocess.run(['c++','-std=c++17','-O3','-ftrapv',HERE/'verify.cpp','-o',exe],check=True)

        def run(p):
            cutoff = 750000 if p == exceptional else 800000
            sine_floor = isqrt(Q*Q-cutoff*cutoff)
            command = [exe, '29', *map(str, p), str(cutoff), str(sine_floor)]
            line = subprocess.check_output(command, input=table_text, text=True).strip()
            fields = line.split()
            assert fields[:5] == ['groups', *map(str,p), '349000..481000']
            assert fields[fields.index('unresolved')+1] == '0' and int(fields[-1]) > Q
            return f'cosine at most {cutoff}/{Q}: {line}'

        with ThreadPoolExecutor(max_workers=workers) as pool:
            for line in pool.map(run, remaining):
                print(line, flush=True)
    print('All 90 partitions covered at cosine limit 3/4; 89 also covered at 4/5.')


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)
