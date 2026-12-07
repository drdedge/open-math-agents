"""Replay lifted Gram certificates conditional on a high-asymmetry face and an incident face."""

import json
from pathlib import Path
import sys

from lifted_gram_check import TREES, dim, gram_rows, ix, normal, rank_one_psd, sum_forms, tensor


def lifted_forms(labels, high, incident, second, lower):
    index = {label: i for i, label in enumerate(labels)}
    pairs = {label[1:] for label in labels[1:] if type(label[0]) is int}
    omissions = [(incident, 23, 11)]
    if second is not None:
        omissions.append((second, 11, 4))
    assert (0, 0) in pairs and (high + 1, high + 1) in pairs
    for a, b in pairs:
        assert type(a) is type(b) is int and 0 <= a <= b <= 8
        assert all(((k, a, b) in index) == (k + 1 not in (a, b)) for k in range(8))
    for label in labels[1:]:
        if type(label[0]) is int:
            k, a, b = label
            assert 0 <= k < 8 and k + 1 not in (a, b)
        else:
            assert label[0] == 'omission' and len(label) in (2, 3)
            k = label[-1]
            b = label[1] if len(label) == 3 else incident
            assert (len(label) == 3 or second is None) and b in (incident, second)
            assert type(k) is int and k in range(8) and k not in (high, b)

    def unit(label):
        return {index[label]: 1} if label in index else {}

    def moment(k, a, b):
        return unit((k, a, b))

    def total(a, b):
        return sum_forms(*[(1, moment(k, a, b)) for k in range(8)])

    def divergence(weights, indices):
        for r in range(8):
            yield sum_forms(
                *[(1, tensor(weight, {ix(k, r): 1})) for k, weight in enumerate(weights)],
                *[(1, {ix(i, r): 1}) for i in indices],
            )

    root = {0: 1}
    positive = [root, sum_forms((128, total(high + 1, high + 1)), (-707, root))]
    equalities = []
    for a, b in pairs:
        if a == 0:
            form = sum_forms((1, total(a, b)), (-3, root))
            equalities.extend(tensor(form, {i: 1}) for i in range(dim))
        if a == b and a > 0:
            positive.append(sum_forms((6, root), (-1, total(a, a))))
        equalities.extend(divergence([moment(k, a, b) for k in range(8)], [i - 1 for i in (a, b) if i]))
        for k in range(8):
            z = moment(k, a, b)
            if not z:
                continue
            positive.append(z)
            mass = moment(k, 0, 0)
            if b == 0:
                positive.append(sum_forms((3, root), (-4, mass)))
            elif a == 0:
                positive.append(sum_forms((4, mass), (-1, z)))
            else:
                first, other = moment(k, 0, a), moment(k, 0, b)
                assert first and other
                positive.extend((
                    sum_forms((4, first), (-1, z)),
                    sum_forms((4, other), (-1, z)),
                    sum_forms((16, mass), (-4, first), (-4, other), (1, z)),
                ))

    for j, cap, scale in omissions:
        pair = tuple(sorted((high + 1, j + 1)))
        if pair in pairs:
            mass = total(*pair)
        else:
            weights = [unit(('omission', j, k)) for k in range(8)]
            if second is None and not any(weights):
                weights = [unit(('omission', k)) for k in range(8)]
            assert all(bool(weight) == (k not in (high, j)) for k, weight in enumerate(weights))
            positive.extend(weight for weight in weights if weight)
            mass = sum_forms(*[(1, weight) for weight in weights])
            equalities.extend(divergence(weights, (high, j)))
        positive.append(sum_forms((cap, root), (-scale, mass)))
        if lower:
            positive.append(sum_forms((4, mass), (-7, root)))
    return equalities, positive


def verify(data):
    tree_number, high, incident = (data[key] for key in ('tree', 'strong', 'incident'))
    second = data.get('second')
    assert tree_number in (108, 114) and type(high) is int
    assert 0 <= high <= (1 if tree_number == 108 else 2)
    assert type(incident) is int and incident in range(8) and incident != high
    if second is not None:
        assert type(second) is int and second in range(8) and second not in (high, incident)
    labels = [tuple(label) for label in data['variables']]
    assert labels[0] == ('X',) and len(set(labels)) == len(labels)
    lower = data.get('omission_lower', False)
    assert type(lower) is bool
    eq, positive = lifted_forms(labels, high, incident, second, lower)
    identities = {normal(row) for row in eq}
    grammars = gram_rows(TREES[tree_number], 0)
    grammars.remove(((0, -1),))
    for h, last in data['anchors']:
        assert h == 0 and type(last) is int and last in range(8)
        grammars.add(normal(sum_forms((-1, {0: 1}), (-3, {ix(0, last): 1}))))
    if 'high_anchor' in data:
        witness = data['high_anchor']
        assert type(witness) is int and witness in (incident, second)
        grammars.add(normal(sum_forms((-1, {ix(high, high): 1}), (-3, {ix(high, witness): 1}))))

    allowed_factors = {}
    for factor in positive:
        allowed_factors.setdefault(tuple(sorted(factor)), []).append(factor)

    def allowed(row):
        blocks = {}
        for coord, value in row.items():
            block, item = divmod(coord, dim)
            blocks.setdefault(block, {})[item] = value
        for factor in allowed_factors.get(tuple(sorted(blocks)), ()):
            pivot = min(factor)
            block = blocks[pivot]
            if any(sum_forms((factor[pivot], blocks[i]), (-value, block)) for i, value in factor.items()):
                continue
            gram = sum_forms((1 if factor[pivot] > 0 else -1, block))
            if normal(gram) in grammars or rank_one_psd(gram):
                return True
        return False

    residual = [0] * (dim * len(labels))
    for weight, terms in data['dual']:
        assert type(weight) is int
        row = {int(i): value for i, value in terms.items()}
        assert row and all(0 <= i < len(residual) and type(value) is int and value for i, value in row.items())
        assert normal(row) in identities or (weight >= 0 and allowed(row)), (weight, row)
        for i, value in row.items():
            residual[i] += weight * value
    assert residual == data['residual']
    assert residual[0] + 12 * sum(abs(x) for x in residual[1:]) < 0
    return tree_number, high, incident, second, data.get('high_anchor')


def main():
    for filename in sys.argv[1:]:
        data = json.loads(Path(filename).read_text())
        branch = verify(data)
        print(f'Checked incidence branch {branch} with {len(data["dual"])} integer terms')


if __name__ == '__main__':
    main()
