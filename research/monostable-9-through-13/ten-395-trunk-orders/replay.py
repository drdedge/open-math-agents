"""Verify new weak-order exclusions using the root-opposite and mass moments."""
import gzip
import json
import sys
from fractions import Fraction as F
from pathlib import Path

here = Path(__file__).resolve().parent
prior = here.parent / 'ten-395-tilted-orders'
sys.path.insert(0, str(prior))
from replay import tilted_model
from cov import certify, col, raw


def model(prefix):
    order = list(map(int, prefix))
    n, equations, inequalities, groups, cones = tilted_model(order, [0])
    # The 11-dimensional blocks already contain their 10-dimensional minors.
    cones = [(d, slots) for d, slots in cones if d == 11]
    for _, slots in cones:
        weight = slots[0]
        for slot, sign, lower in [
            (col(0, 7), -1, F(1, 6)),
            (55 + 6, 1, F(3, 25)),
            (55 + 7, 1, F(3, 20)),
            (55 + 3, -1, F(2, 35)),
        ]:
            inequalities.append(raw((sign, slots[slot]), (-lower, weight)))
        norm = slots[col(7, 7)]
        inequalities.append(raw((1, norm), (-F(37, 100)**2, weight)))
        inequalities.append(raw((-1, norm), (F(13, 20)**2, weight)))
    return n, equations, inequalities, groups, cones


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions to verify certificates.')
    import runpy
    runpy.run_path(str(here / "short_arm.py"))["main"]()
    runpy.run_path(str(here / 'inclination.py'))['verify'](model, col, raw, certify)
    runpy.run_path(str(here / 'ordered_leaf.py'))['main']()
    runpy.run_path(str(here / 'middle_projection.py'))['main']()
    orders = json.loads((prior / 'remaining.json').read_text())
    excluded = set()
    for path in sorted(here.glob('prefix-*.gz')):
        prefix = path.stem.split('-')[1]
        assert certify(model(prefix), json.loads(gzip.decompress(path.read_bytes())))
        excluded.update(order for order in orders if order.startswith(prefix))
        print('Verified', prefix)
    remaining = [order for order in orders if order not in excluded]
    assert remaining == json.loads((here / 'remaining.json').read_text())
    print(len(excluded), 'excluded;', len(remaining), 'of 61 weak orders survive.')


if __name__ == '__main__':
    main()
