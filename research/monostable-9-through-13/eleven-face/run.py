"""Run the complete frozen eleven-face proof with the Python standard library."""
import json
import os
from pathlib import Path
import runpy
import sys

root=Path(__file__).resolve().parent
os.chdir(root)
sys.path.insert(0,str(root))
if not __debug__:
    raise RuntimeError("Proof assertions require Python without -O.")
runpy.run_path(str(root/'two_arms.py'),run_name='__main__')
proof=runpy.run_path(str(root/'adaptive.py'),run_name='__main__')
assert dict(proof['counts'])=={1:1,2:41,3:277,4:509,5:286,6:89}
def encode(tree):
    return '('+''.join(sorted(encode(t) for t in tree))+')'
labels=sorted(set(map(encode,proof['excluded'])))
assert len(labels)==1203
manifest=root/'excluded_shapes.json'
if '--build-manifest' in sys.argv:
    manifest.write_text(json.dumps(labels,separators=(',',':'))+'\n')
assert json.loads(manifest.read_text())==labels
print("Verified all 1,203 canonical shape strings.")
