"""Replay affine minima and robust neighborhoods about the five rank-three controls."""
from pathlib import Path
import importlib.util,json,sys
assert __debug__, "Run this exact checker without -O."
HERE=Path(__file__).resolve().parent
RESEARCH=Path(sys.argv[1]).resolve() if len(sys.argv)>1 else HERE.parent
def load(name,file):
    spec=importlib.util.spec_from_file_location(name,file)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module
sys.path.insert(0,str(RESEARCH/'ten-affine-controls'))
check=load('ten_controls_replay',RESEARCH/'ten-affine-controls/replay.py').check_one
certify=load('ten_neighborhood_replay',RESEARCH/'ten-affine-neighborhoods/replay.py').certify
trials={r['id']:r for r in json.loads((HERE/'trials.json').read_bytes())}
assert set(trials)=={'8796','8973','8976','9873','9876'}
for key,trial in sorted(trials.items()):
    check(HERE,HERE/'inputs'/f'{key}.json',trials)
    certify(HERE,key,trial)
