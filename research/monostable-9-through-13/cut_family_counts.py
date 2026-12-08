"""Combine checked chamber ledgers, counting each deletion, mask and cut size once."""
import ast
import json
from collections import Counter
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parent


def split_counts(line):
    known, total = line.split(' of ')
    return dict(ast.literal_eval(known)), dict(ast.literal_eval(total))


def load_rows(path, size):
    rows = json.loads(path.read_text())
    masks = [row[0] for row in rows]
    assert masks == sorted(set(masks))
    assert all(mask.bit_count() == size for mask in masks)
    return rows


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    lines = (ROOT/'thirteen-four-vertex-cuts/ALL-SANDWICH.txt').read_text().splitlines()
    hull, total = split_counts(next(line[8:] for line in lines if line.startswith('covered ')))
    pair_hull, pair_total = split_counts(next(line[8:] for line in lines if line.startswith('(9, 10) ')))

    # Sizes 1 through 4 have full-family certificates in the linked replays.
    assert [total[k] for k in range(1,5)] == [1820,2730,4917,7289]
    four = json.loads((ROOT/'thirteen-four-polarized-cones/REPLAY.txt').read_text())
    assert four['combined_certified'] == total[4] and four['open'] == 0
    covered = dict(hull)
    for k in range(1,5):
        covered[k] = total[k]

    # The five-vertex census assigns every mask to a single stage, with two supplements.
    five = ROOT/'thirteen-five-all-controls'
    stages = Counter()
    unresolved = []
    for i,j in combinations(range(14),2):
        rows = load_rows(five/'ledgers'/f'{i:02}-{j:02}.json',5)
        stages.update(row[2] for row in rows)
        unresolved.extend([i,j,row[0]] for row in rows if not row[2])
    supplement = json.loads((five/'supplement.json').read_text())
    assert [row[:3] for row in supplement] == unresolved and all(row[3] == 1 for row in supplement)
    assert stages == {0:2,1:5197,2:3660,3:8} and sum(stages.values()) == total[5]
    covered[5] = total[5]

    # Size-six stages are disjoint and include all masks in the earlier pilot.
    six_stages = Counter()
    for i,j in combinations(range(14),2):
        rows = load_rows(ROOT/'thirteen-six-all-controls/ledgers'/f'{i:02}-{j:02}.json',6)
        assert all(row[1] == 8 for row in rows)
        six_stages.update(row[2] for row in rows)
    assert six_stages == {1:3448,2:5563,3:15,4:10}
    assert sum(six_stages.values()) == total[6]
    covered[6] = total[6]
    open_on_pair = 0
    for size in range(7,11):
        rows = load_rows(ROOT/'thirteen-large-cuts-09-10'/f'size-{size}.json', size)
        counts = Counter(row[1] for row in rows)
        assert len(rows) == pair_total[size] and counts[1] == pair_hull[size]
        assert set(counts) <= {0,1,2,3,4}
        covered[size] += len(rows)-counts[1]-counts[0]
        open_on_pair += counts[0]

    # The seven-vertex batch includes (9,10), whose full ledger is already counted.
    fixed = ROOT/'thirteen-seven-all-controls'
    manifest = json.loads((fixed/'manifest.json').read_text())
    pairs = [tuple(pair) for pair in manifest['pairs']]
    assert len(pairs) == len(set(pairs)) and (9,10) in pairs
    seven_stages = Counter()
    pilot_masks = {row[0] for row in load_rows(ROOT/'thirteen-large-cuts-09-10/size-7.json', 7)}
    prior_pairs = {tuple(pair) for pair in manifest['prior_pairs']}
    assert len(prior_pairs)==45 and prior_pairs <= set(pairs)
    added_since_prior = 0
    for i,j in pairs:
        rec = json.loads((fixed/'ledgers/size-7'/f'{i:02}-{j:02}.json').read_text())
        rows = rec['rows']
        assert rec['pair'] == [i,j] and rec['size'] == 7
        masks = [r[0] for r in rows]
        assert masks == sorted(set(masks)) and all(m.bit_count()==7 for m in masks)
        counts = Counter(r[2] for r in rows)
        assert set(counts) <= {1,2,3,4}
        prefix = f'({i}, {j}) '
        hits, all_masks = split_counts(next(line[len(prefix):] for line in lines if line.startswith(prefix)))
        assert (counts[1],len(rows)) == (hits.get(7,0),all_masks[7])
        seven_stages.update(counts)
        if (i,j) == (9,10):
            assert set(masks) == pilot_masks
        else:
            covered[7] += len(rows)-counts[1]
        if (i,j) not in prior_pairs:
            added_since_prior += len(rows)-counts[1]
    assert [seven_stages[k] for k in range(5)] == manifest['stages']
    assert sum(seven_stages.values()) == manifest['masks']
    assert added_since_prior == manifest['additional_to_prior']
    assert manifest['masks']-added_since_prior == manifest['overlap_with_prior']
    cuts = load_rows(ROOT/'thirteen-ten-cut-00-02/ledger.json',10)
    hits, all_masks = split_counts(next(line[7:] for line in lines if line.startswith('(0, 2) ')))
    stages = Counter(r[2] for r in cuts)
    assert len(cuts)==all_masks[10]==24 and stages=={1:1,2:23} and hits[10]==1
    covered[10] += stages[2]
    assert sum(covered.values()) == manifest['total'] == manifest['prior_fixed_total']+added_since_prior

    print('Deletion (9,10):',sum(pair_total.values())-open_on_pair,'of',sum(pair_total.values()))
    print('By removal size:', [(k,covered[k],total[k]) for k in sorted(total)])
    print('Combined:',sum(covered.values()),'of',sum(total.values()))


if __name__ == '__main__':
    main()
