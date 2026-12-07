"""Exact physical checks for the source witness and retained rational controls."""
from fractions import Fraction
from pathlib import Path
import json
from exact import verify

root=Path(__file__).resolve().parent
data=json.loads((root/'source-rank3.json').read_text())
v=data['points']
feet=[[Fraction(x*v[0][0],sum(t*t for t in row)) for x in row] for row in v]
baseline=verify(feet)
assert verify(feet,details=True)==json.loads((root/'rank3-centroid.json').read_text())
assert baseline==json.loads((root/'rank3-exact.json').read_text())
print('Original rank-three witness:',baseline['faces'],'faces;',baseline['vertices'],'vertices; stable facets',baseline['stable'])
for control in json.loads((root/'rational-controls.json').read_text()):
    result=verify(control['integer_feet'])
    assert result==control['result']
    print(control['source'],control['index'],result['faces'],result['vertices'],result['stable'])
