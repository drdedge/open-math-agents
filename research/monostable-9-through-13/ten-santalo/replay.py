"""Replay the stable faces of the listed rational projective and affine images."""
import json
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ten-affine-controls"))
from proof_core import det, dot, geom

GROUPS = {
    "inputs": ("ten-affine-controls/inputs", [324, 341, 707, 712, 713, 715, 716, 717, 718]),
    "seven-rank3": ("ten-affine-seven/inputs", [545, 546, 547]),
    "stricter-rank3": ("ten-conditioned/controls", [545, 546, 547]),
}


def check(points, record):
    coordinates, factor, expected = record
    shift = list(map(Fraction, coordinates))
    assert len(shift) == 3 and len(factor) == 3
    assert all(len(row) == 3 and all(type(v) is int for v in row) for row in factor)
    assert det(*factor)
    translated = [[v - t for v, t in zip(row, shift)] for row in points]
    normals, offsets, _ = geom(range(10), translated, [1] * 10)
    polar = [[dot(n, col) / h for col in zip(*factor)] for n, h in zip(normals, offsets)]
    margins = [max(dot(x, y) - dot(x, x) for j, y in enumerate(polar) if j != i)
               for i, x in enumerate(polar)]
    assert all(margins)
    stable = [i for i, margin in enumerate(margins) if margin < 0]
    assert len(stable) == 2 and stable == expected
    return shift, stable


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions for the exact replay.")
    records = json.loads((HERE / "controls.json").read_text())
    assert set(records) == {f"{group}-{k}" for group, (_, keys) in GROUPS.items() for k in keys}
    count = 0
    for group, (source, keys) in GROUPS.items():
        for k in keys:
            points = json.loads((HERE.parent / source / f"{k}.json").read_text())[1]
            rows = records[f"{group}-{k}"]
            assert len(rows) == 9
            endpoint = list(map(Fraction, rows[-1][0]))
            assert any(endpoint)
            for step, row in enumerate(rows):
                shift, stable = check(points, row)
                assert bool(step) == any(shift)
                assert all(abs(x - Fraction(step, 8)*y) <= Fraction(1, 10000)
                           for x, y in zip(shift, endpoint))
                count += 1
            print(f"{group}-{k}: nine images with two stable faces; endpoint labels {stable}.")
    assert count == 135
    print("135 rational images across 15 coordinate sets, including 120 nonzero translations.")


if __name__ == "__main__":
    main()
