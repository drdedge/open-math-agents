"""Verify affine facet-section inequalities on every archived common-mass projection."""
from fixed_sections import generate_points
from sections import exact_check
import json
from pathlib import Path
from collections import Counter
R=Path(__file__).resolve().parent
d=json.loads((R/'section-duals.json').read_text());tally=Counter()
pts=dict(generate_points())
assert set(pts)==set(d)
for k,(ls,w) in d.items():
    assert ls in ([0],list(range(12)))
    assert exact_check(pts[k],ls,2,w)>0
    tally[len(ls)]+=1
print('Fixed planar projections excluded by number of source columns',tally)
