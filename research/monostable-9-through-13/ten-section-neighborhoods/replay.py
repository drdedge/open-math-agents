"""Recheck the six physical section boxes and the earlier half-area exclusions."""
from fractions import Fraction
from pathlib import Path
import json
import subprocess
import sys

here = Path(__file__).resolve().parent
root = here.parent
sys.path.insert(0, str(root / "ten-physical-mass/strict"))
import boxes
import physical

def fixture(key):
    directory = root / ("ten-all-source/planar-data" if key in ("431", "432") else "ten-142/widearea")
    return json.loads((directory / f"{key}.json").read_text())

def points(key):
    _, normals = fixture(key)
    return [tuple(Fraction(c, normals[0][0]) for c in normal) for normal in normals]

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    old = subprocess.check_output([sys.executable, "-IB", root/"ten-142/section_check.py"], text=True)
    assert "Historical central sections excluded: 40 ; exceptions [431, 432]" in old
    assert old.count("exposed 3D control;") == 5
    assert old.count("least half-area fraction") == 4
    previous = json.loads((root/"ten-physical-mass/strict/boxes.json").read_text())
    assert previous["432"][1] == "1/1000"
    assert fixture("432") == json.loads((root/"ten-physical-mass/strict/432.json").read_text())
    assert {p.stem for p in (root/"ten-142/widearea").glob("*.json")} == {"8973","8976","9873","9876"}
    boxes.points = physical.points = points
    records = json.loads((here/"neighborhoods.json").read_text())
    assert set(records) == {"431","432","8973","8976","9873","9876"}
    for key, (sources,pivot,radius,dual) in sorted(records.items()):
        assert sources == (list(range(10)) if key == "432" else [0])
        radius = Fraction(radius)
        assert radius == Fraction(1,3000 if key=="431" else 300 if key=="432" else 1000)
        gap, actual = boxes.bound(key, sources, dual, radius)
        _,_,_,error,_ = boxes.sections(key,radius)
        assert gap > 0 and actual == pivot and min(error) >= radius
        print(f"{key}: pivot {pivot}, radius {radius}, verified positive rational dual gap.")
    print("All 42 historical normal projections and all nine additional tree-142 controls excluded as central sections at the proposed volume centroid.")
if __name__ == "__main__":
    main()
