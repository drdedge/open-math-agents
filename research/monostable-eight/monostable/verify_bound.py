"""Replay every lower-bound exclusion and print the certified face-count interval."""

import gzip
import json
from pathlib import Path

import check_trees
import height_six_partial_check
import height_six_ray_check
import height_six_support_check
import lifted_gram_check
import reshetov_check
import root_gap_check
import separation_check


def main():
    root = Path(__file__).parent
    eight = {check_trees.canonical_shape(row['parents']) for row in
             json.loads((root / 'tree_certificates.json').read_text())}
    with gzip.open(root / 'lifted_gram_certificates.json.gz', 'rt') as stream:
        cases = set(json.load(stream))
    assert cases == {'91', '114'}
    lifted = {check_trees.canonical_shape(lifted_gram_check.TREES[int(case)]) for case in cases}
    final = {check_trees.canonical_shape(height_six_ray_check.PARENTS)}
    assert len(eight) == 112 and len(lifted) == 2 and len(final) == 1
    assert eight | lifted | final == check_trees.shapes(8)

    separation_check.main()
    check_trees.main()
    root_gap_check.main()
    lifted_gram_check.main()
    height_six_partial_check.main()
    height_six_support_check.main()
    height_six_ray_check.main()
    upper = reshetov_check.verify_upper()
    assert upper == 14
    print(json.dumps({'interval': ['9', str(upper)]}))


if __name__ == '__main__':
    main()
