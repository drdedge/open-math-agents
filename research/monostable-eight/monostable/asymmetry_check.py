"""Verify lower bounds on centroid asymmetry for the three remaining trees."""

from fractions import Fraction
from pathlib import Path
import json

from check_trees import canonical_shape, shapes, verify_tree


def main():
    directory = Path(__file__).resolve().parent
    excluded = json.loads((directory / "tree_certificates.json").read_text())
    covered = {canonical_shape(item["parents"]) for item in excluded}
    remaining = shapes(8) - covered
    entries = json.loads((directory / "asymmetry_certificates.json").read_text())
    assert len(entries) == len(remaining) == 3
    checked = set()
    for entry in entries:
        parents = entry["parents"]
        assert len(parents) == 7
        assert all(type(p) is int and 0 <= p < i for i, p in enumerate(parents, 1))
        shape = canonical_shape(parents)
        assert shape in remaining and shape not in checked
        checked.add(shape)
        limit = (entry["numerator"], entry["denominator"])
        assert Fraction(*limit) >= Fraction(11, 4)
        count = verify_tree(parents, entry["proof"], shortest=True, ratio=limit)
        print(f"Tree {tuple(parents)} requires centroid asymmetry > {Fraction(*limit)}")
        print(f"  Verified {count} exact matrix inequalities")
    assert remaining == checked
    print("Every eight-face example requires centroid asymmetry > 11/4")

    focused = json.loads((directory / "focused_asymmetry_certificates.json").read_text())
    assert len(focused) == len(remaining)
    checked = set()
    for entry in focused:
        parents = entry["parents"]
        assert len(parents) == 7
        assert all(type(p) is int and 0 <= p < i for i, p in enumerate(parents, 1))
        shape = canonical_shape(parents)
        assert shape in remaining and shape not in checked
        checked.add(shape)
        depths = [0]
        for p in parents:
            depths.append(depths[p] + 1)
        limit = entry["max_depth"]
        assert type(limit) is int and limit == max(depths) - 5
        tightened = {i for i, depth in enumerate(depths) if depth <= limit}
        if tuple(parents) == (0, 0, 1, 3, 4, 5, 6):
            tightened = {0, 1}
        ratio = (entry["numerator"], entry["denominator"])
        assert Fraction(*ratio) == Fraction(11, 4)
        count = verify_tree(parents, entry["proof"], shortest=True, ratio=ratio, tighten=tightened)
        print(f"Height {max(depths)} requires asymmetry > 11/4 opposite a face in {sorted(tightened)}")
        print(f"  Verified {count} exact matrix inequalities")
    assert remaining == checked


if __name__ == "__main__":
    main()
