"""Verify the 42 homothetic footprint sandwich certificates."""
import json
import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from probe import area, dot, polygon, split, src, tria, weights
from replay import ids

direction = (-5, -1)
scale = Fraction(1001, 1000)


def projection_ratio(path):
    normals = json.loads(path.read_text())[1]
    footprint = polygon(normals)

    def g(point):
        return dot(direction, point)

    triangles = list(tria(footprint))
    total_area = sum(area(t) for t in triangles)
    moment = sum(sum(weights(t, g)) for t in triangles)
    negative = list(tria(split(footprint, direction, -1)))
    negative_mass = sum(sum(weights(t, lambda q: -g(q))) for t in negative)
    second_moment = sum(dot(weights(t, g), [g(q) for q in t]) for t in negative)
    assert negative_mass > 0
    return (3 * moment - total_area * scale**4 * second_moment / negative_mass) / (
        12 * scale**3 * negative_mass
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions for this replay.")
    assert set(ids) == {int(p.stem) for p in src.glob("*.json")}
    ratios = [(projection_ratio(src / f"{i}.json"), i) for i in ids]
    worst, tree = min(ratios)
    assert len(ratios) == 42 and tree == 431 and worst > Fraction(1044, 1000)
    print(f"Verified {len(ratios)} polygons. Minimum ratio exceeds 1.044 at tree {tree}.")
