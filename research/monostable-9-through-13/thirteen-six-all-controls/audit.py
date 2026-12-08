"""Cross-check each saved pair against the published retained-hull census."""
import ast
from collections import Counter
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
REFERENCE = (ROOT.parent
             / 'thirteen-four-vertex-cuts/ALL-SANDWICH.txt')


def audit():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    expected = {}
    for line in REFERENCE.read_text().splitlines():
        match = re.fullmatch(r'(\(\d+, \d+\)) (\[.*\]) of (\[.*\])', line)
        if match:
            pair, hits, candidates = map(ast.literal_eval, match.groups())
            expected[pair] = (dict(hits).get(6, 0), dict(candidates)[6])
    pattern_counts = {}
    for line in REFERENCE.with_name('ALL-PATTERNS.txt').read_text().splitlines():
        match = re.fullmatch(r'(\(\d+, \d+\)) (\[.*\])', line)
        if match:
            pair, counts = map(ast.literal_eval, match.groups())
            pattern_counts[pair] = dict(counts)[6]
    assert len(expected) == 91
    assert pattern_counts == {p: counts[1] for p, counts in expected.items()}
    stages = Counter()
    checked = []
    unresolved = []
    for path in sorted((ROOT / 'ledgers').glob('*.json')):
        pair = tuple(map(int, path.stem.split('-')))
        rows = json.loads(path.read_text())
        masks = [row[0] for row in rows]
        assert masks == sorted(set(masks))
        assert all(0 <= m < 2**20 and m.bit_count() == 6 for m in masks)
        assert (sum(row[2] == 1 for row in rows), len(rows)) == expected[pair]
        for mask, edges, stage, nodes, cells in rows:
            assert edges == 8 and stage in range(5)
            if stage == 1:
                assert nodes == cells == 0
            elif stage > 1:
                assert nodes >= cells > 0
            else:
                unresolved.append([*pair, mask])
            stages[stage] += 1
        checked.append(pair)
    assert checked == sorted(expected)
    assert [stages[k] for k in range(5)] == [0, 3448, 5563, 15, 10]
    return dict(pairs=len(checked), tested=sum(stages.values()),
                stage_counts=[stages[k] for k in range(5)], unresolved=unresolved,
                checked=checked)


if __name__ == '__main__':
    print(json.dumps(audit()))
