"""Check the secondary support branches that have closed in height six."""

import gzip
import json
from pathlib import Path

from lifted_gram_check import TREES, dot, sum_forms, vector, verify


def main():
    source = Path(__file__).with_name('height_six_support_certificates.json.gz')
    with gzip.open(source, 'rt') as stream:
        data = json.load(stream)
    tree = 108
    expected_roots = {5, 6}
    remaining_minimum = 2
    direction = [1, 1, 0, 1, 1, 1, 1, 1]
    c = dict(enumerate(direction))
    assert set(map(int, data)) == expected_roots
    for root_key, cases in data.items():
        root = int(root_key)
        assert set(map(int, cases)) == set(range(8)) - {remaining_minimum}
        terms = 0
        for case_key, proof in cases.items():
            k = int(case_key)
            extra = []
            if k == 7:
                extra.extend(dot(vector(0), sum_forms((1, vector(0)), (3, vector(j)))) for j in range(root))
                extra.extend(dot(c, sum_forms((1, vector(j)), (-1, vector(k)))) for j in range(8) if j != k)
            counted, _ = verify(proof, TREES[tree], tree, root, [[1, direction, k]], extra)
            terms += counted
        print(f'Height six, root {root}: seven secondary alternatives excluded using {terms} exact terms')


if __name__ == '__main__':
    main()
