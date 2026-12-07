"""Recompute every face verdict for the saved rational 13-face control."""
import json
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / 'thirteen-construction'))
from exact import verify

if not __debug__:
    raise RuntimeError('Run with assertions enabled.')
data = json.loads((here / 'control.json').read_text())
result = verify(data['rational_feet'])
assert result == data['exact']
print(f"{result['faces']} faces, {result['vertices']} vertices, stable on {result['stable']}")
