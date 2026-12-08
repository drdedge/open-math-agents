"""Exact verification of the tilted, facet-weighted Gram certificates for tree 395."""
import gzip
import json
import sys
from fractions import Fraction as F
from functools import cache
from itertools import permutations
from pathlib import Path

here = Path(__file__).resolve().parent
top = here.parent
sys.path[:0] = [str(top / 'ten-physical-roots/model'), str(top / 'ten-112-conditions')]
from cov import col, raw, certify
from edge_prefix import model as first_moment_model
from foot import D, coord, trees
sys.path.insert(0, str(top / 'ten-physical-roots/ten-ranked'))
import rank
from geometry import geometry

tree = trees[395]
assert tree == (0, 1, 2, 0, 4, 5, 6, 7, 7)


def read(name):
    with gzip.open(here / name, 'rt') as stream:
        return json.load(stream)


def tilted_model(order, sources):
    n, equations, inequalities, groups, cones = first_moment_model(tree, order[0], sources, order)
    original_size = n
    assert n % D == 0
    n += 9 * (original_size // D)

    def projection(weight, i):
        if i == 0:
            return {}
        return {original_size + 9 * (index // D) + i - 1: c for index, c in weight.items()}

    base_cones = [(10, [coord(i) for i in range(D)]), *cones]
    shallow = F(553, 2000)
    leaf = F(705, 2000)
    signed_caps = [0, shallow, shallow, -F(39, 140), shallow, shallow, F(1, 4), F(27, 100), leaf, leaf]
    for dimension, slots in base_cones:
        assert dimension == 10
        weight = slots[0]
        assert all(index % D == 0 for index in weight)
        horizontal = [projection(weight, i) for i in range(10)]
        cones.append((11, [*slots, *horizontal, weight]))
        for i, cap in enumerate(signed_caps[1:], 1):
            sign = -1 if i == 3 else 1
            inequalities.append(raw((cap, weight), (sign, slots[col(0, i)]), (F(sign, 2), horizontal[i])))
        inequalities.extend([horizontal[6], raw((1, horizontal[7]), (-F(1, 10), weight))])

    start = 1
    for h in [-1, *sources]:
        group = {k: coord(D * (start + i)) for i, k in enumerate(k for k in range(10) if k != h)}
        start += len(group)
        for j in range(1, 10):
            equations.append(raw((-1, projection(coord(0), j)), *[(1, projection(q, j)) for q in group.values()]))
        target = [(1, projection(coord(0), h))] if h >= 0 else []
        multiplier = 3 if h >= 0 else 1
        equations.append(raw(*target, *[(multiplier, projection(q, k)) for k, q in group.items()]))
    assert start * D == original_size
    return n, equations, inequalities, groups, cones


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions to verify certificates.')
    import runpy
    for checker in ('trunk.py', 'angles.py'):
        runpy.run_path(str(here / checker))['main']()
    rank.base = cache(lambda p: rank.forms(p, -1) + geometry(p))
    old = read('prior.gz')
    root = (1,) + (0,) * 9
    for key, dual in old.items():
        assert rank.verify(rank.rows(tree, [(root, tuple(map(int, key)))]), dual)
    # The deepest-leaf result and the transposition 8 <-> 9 allow fixing 8 first.
    old_survivors = {''.join(o) for o in permutations('0123456789', 4) if o[0] == '8'
                     and all(''.join(o[:d]) not in old for d in range(1, 5))}
    assert len(old_survivors) == 13
    new_survivors = set(old_survivors)
    for key in ('873', '8791', '8792', '8932', '8971', '8972'):
        dual = read('lift-' + key + '.gz')
        assert certify(tilted_model(tuple(map(int, key)), [0, 4]), dual)
        new_survivors = {s for s in new_survivors if not s.startswith(key)}
        mirrored = key.translate(str.maketrans('89', '98'))
        print(f'Tree 395 excludes weak root-projection prefixes {key} and {mirrored}.')
    assert new_survivors == {'8793','8796','8937','8973','8976'}
    print(f'{len(old_survivors)} baseline orders, {len(new_survivors)} remaining: ' + ' '.join(sorted(new_survivors)))

    from rankcov import original, added
    from primitives import sym, unit
    from rules import combine
    from verify import cert
    projections = [sym(unit[0], u) for u in unit]
    full_orders = set()
    for start in sorted(new_survivors):
        duals = read('full-' + start + '.gz')
        for key, dual in duals.items():
            order = tuple(map(int, key))
            assert key.startswith(start) and len(set(key)) == len(key)
            rows = original(tree, order[0]) + added(tree, order[:4])
            for d in range(4, len(order)):
                rows.extend(combine((1, projections[j]), (-1, projections[order[d]]))
                            for j in range(10) if j not in order[:d+1])
            assert cert(rows, dual)
        for tail in permutations(set('123456789') - set(start)):
            order = start + ''.join(tail) + '0'
            if not any(order.startswith(k) for k in duals):
                full_orders.add(order)
    assert len(full_orders) == 141
    print(f'Exact Gram comparisons leave {len(full_orders)} full orders under the five prefixes.')

    for key in ('87931', '87961', '87962', '87965', '89731', '89761', '89762', '89765'):
        dual = read('lift-' + key + '.gz')
        assert certify(tilted_model(tuple(map(int, key)), [0, 4]), dual)
        full_orders = {o for o in full_orders if not o.startswith(key)}
    assert sorted(full_orders) == json.loads((here / 'remaining.json').read_text())
    print(f"Eight additional tilted moment certificates leave {len(full_orders)} full orders.")


if __name__ == '__main__':
    main()
