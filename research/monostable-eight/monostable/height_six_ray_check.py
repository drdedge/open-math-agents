"""Check both final height-six branches using exact primal ray moment inequalities."""

import gzip
import json
from pathlib import Path

from lifted_gram_check import TREES, dot, sum_forms, tensor, vector, verify


TREE = 108
PARENTS = TREES[TREE]
SECONDARY_DIRECTION = [1, 1, 0, 1, 1, 1, 1, 1]


def verify_branch(proof, root):
    labels = [tuple(label) for label in proof['variables']]
    variables = {key: i for i, key in enumerate(labels)}
    expected = {('X',), *((k, 0, 0) for k in range(8))}
    expected.update((k, a, b) for k in range(8) for i in range(1, 9) if i != k + 1
                    for a, b in ((0, i), (i, i)))
    assert set(variables) == expected and len(labels) == len(expected)

    def weight(k, a, b):
        return {variables[k, a, b]: 1}

    def facet_moments(facet, slack):
        return weight(facet, 0, 0), weight(facet, 0, slack + 1), weight(facet, slack + 1, slack + 1)

    # The only possible blocker on each of these edges is the designated parent.
    # A strictly improving linear direction at a polar vertex improves at a neighbor.
    # The same conclusion holds for a distinct weak blocker when there is no strict one,
    # since the maximizing face contains both vertices and there is only one neighbor there.
    positive = []
    for a, b in ((3, 4), (4, 5), (5, 6), (6, 7)):
        for facet, slack in ((a, b), (b, a)):
            mass, mean, moment = facet_moments(facet, slack)
            positive.extend((sum_forms((8, mass), (-3, mean)), sum_forms((3, mean), (-1, moment))))
            for t in (1, 2, 3):
                positive.append(sum_forms((8, moment), (-18 * t, mean), (9 * t * t, mass)))

    # On each listed ray, the displayed facet attains the maximum supporting-normal evaluation.
    # A zero ray gives only zero rows and is covered by the same formulas.
    probes = [(vector(0), 0), *((vector(i), PARENTS[i - 1]) for i in range(3, 8))]
    direction = {i: c for i, c in enumerate(SECONDARY_DIRECTION) if c}
    probes.append((sum_forms((-1, direction)), 2))
    direct = []
    for ray, facet in probes:
        denominator = dot(ray, vector(facet))
        for slack in range(8):
            if slack == facet:
                continue
            mass, mean, moment = facet_moments(facet, slack)
            evaluation = dot(ray, vector(slack))
            for complement in (False, True):
                point = sum_forms((3, denominator), (1, evaluation)) if complement else sum_forms((1, denominator), (-1, evaluation))
                first = sum_forms((4, mass), (-1, mean)) if complement else mean
                second = sum_forms((16, mass), (-8, mean), (1, moment)) if complement else moment
                direct.extend((
                    sum_forms((3, tensor(first, denominator)), (-1, tensor(mass, point))),
                    sum_forms((6, tensor(first, denominator)), (1, tensor(first, point)),
                              (-2, tensor(mass, point)), (-2, tensor(second, denominator))),
                    sum_forms((2, tensor(second, denominator)), (-1, tensor(first, point))),
                ))

    root_order = [dot(vector(0), sum_forms((1, vector(0)), (3, vector(k)))) for k in range(root)]
    secondary_order = [dot(direction, sum_forms((1, vector(k)), (-1, vector(2)))) for k in range(8) if k != 2]
    return verify(proof, PARENTS, TREE, root, [[1, SECONDARY_DIRECTION, 2]],
                  gram_extra=[*root_order, *secondary_order], positive_extra=positive, direct=direct)


def main():
    source = Path(__file__).with_name('height_six_ray_certificates.json.gz')
    with gzip.open(source, 'rt') as stream:
        data = json.load(stream)
    assert set(data) == {'5', '6'}
    for root, proof in data.items():
        terms, _ = verify_branch(proof, int(root))
        print(f'Height six, final branch ({root}, 2): {terms} exact terms')


if __name__ == '__main__':
    main()
