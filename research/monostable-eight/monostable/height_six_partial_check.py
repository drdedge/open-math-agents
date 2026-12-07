"""Verify closed cases of the height-six tree in canonical root support order."""

import gzip
import json
from pathlib import Path

from lifted_gram_check import TREES, verify


def main():
    source = Path(__file__).with_name('height_six_partial_certificates.json.gz')
    with gzip.open(source, 'rt') as stream:
        data = json.load(stream)
    tree = 108
    assert set(data) == {'0', '1', '2', '3', '4', '7'}
    for label, proof in data.items():
        j = int(label)
        # Choose the first j with X00 + 3 X0j <= 0. Earlier inequalities
        # have the opposite sign, with weak inequalities in the relaxation.
        earlier = [[0, [-1, 0, 0, 0, 0, 0, 0, 0], k] for k in range(j)] if j == 7 else []
        count, _ = verify(proof, TREES[tree], tree, j, earlier)
        print(f'Height six, first root support alternative {j}: {count} exact terms')


if __name__ == '__main__':
    main()
