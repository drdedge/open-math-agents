"""Verify the two integer dual certificates and classify the remaining supports."""
from pathlib import Path
import gzip
import json
import sys

here = Path(__file__).resolve().parent
top = here.parent
for folder in ('ten-112-conditions', 'ten-physical-roots/model', 'ten-mixed-orders', 'ten-114-orders'):
    sys.path.insert(0, str(top / folder))
from models import trees
from fasttent import model
from cov import certify
from rules import paths
from verify import marked

cases = [(349, 6, (0, 3), 'tent-03-6.gz'), (395, 7, (0, 4), 'tent-04-7.gz')]
for index, support, sources, name in cases:
    parents = trees[index]
    levels = [len(path) - 1 for path in paths(parents)]
    candidates = [i for i, level in enumerate(levels) if level >= 4]
    deepest = [i for i in candidates if levels[i] == max(levels)]
    assert set(candidates) - set(deepest) == {support}
    assert len({marked(parents, i) for i in deepest}) == 1
    with gzip.open(here / name, 'rt') as stream:
        dual = json.load(stream)
    assert certify(model(parents, support, list(sources), (support,), list(sources)), dual)
    print(f'Tree {index} excludes support {support}. Remaining deepest leaves {deepest}.')
