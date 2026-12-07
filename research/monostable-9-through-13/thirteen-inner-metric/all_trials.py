"""Check every facet of each of the 112 rationalized trials."""
from collections import Counter
from pathlib import Path
import json
import lzma
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'thirteen-construction'))
from exact import verify

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
records = json.loads(lzma.decompress((here / 'all-trials.json.xz').read_bytes()))
assert len(records) == 112
assert len({(r['epoch'],r['drop'],r['root']) for r in records}) == 112
verdicts = Counter()
for record in records:
    outcome = verify(record['feet'])
    assert outcome['faces'] == 13 and outcome['stable'] == record['stable']
    assert outcome['vertices'] == record['vertices']
    verdicts[len(outcome['stable'])] += 1
print('112 exact rational polyhedra. Counts by number of stable faces:', sorted(verdicts.items()))
