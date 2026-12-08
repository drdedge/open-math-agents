"""Verify the three new ten-facet affine families over the rationals."""
import json
import runpy
import sys
from pathlib import Path

here = Path(__file__).resolve().parent
shared = here.parent / "ten-affine-controls"
sys.path.insert(0, str(shared))
check_one = runpy.run_path(str(shared / "replay.py"))["check_one"]
controls = {"545", "546", "547"}
trials = {row["id"]: row for row in json.loads((here / "trials.json").read_text())}
assert set(trials) == controls
assert {f.stem for f in (here / "inputs").glob("*.json")} == controls
assert {f.stem for f in (here / "proofs").glob("*.xz")} == controls
for label in sorted(controls):
    check_one(here, here / "inputs" / (label + ".json"), trials)
print("3 affine families, 30 stable-label exclusions and 3 attaining metrics verified")
