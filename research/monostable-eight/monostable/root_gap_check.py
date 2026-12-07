"""Exact distance from the stable root's polar norm to all lateral norms."""

from fractions import Fraction
from pathlib import Path
import json

from check_trees import canonical_shape, shapes, verify_tree
from separation_check import EXTREME_SEPARATION

ROOT_NORM_GAP = Fraction(1, 100)
PYRAMID_GAP = EXTREME_SEPARATION**3 * ROOT_NORM_GAP / (2916 * 144)


def main():
    root = Path(__file__).resolve().parent
    removed = json.loads((root / "tree_certificates.json").read_text())
    covered = {canonical_shape(item["parents"]) for item in removed}
    remaining = shapes(8) - covered
    data = json.loads((root / "root_gap_certificates.json").read_text())

    # Every depth-one branch must be checked in each surviving orientation.
    groups = {}
    for e in data:
        parents = e["parents"]
        assert len(parents) == 7
        assert all(type(p) is int and 0 <= p < i for i, p in enumerate(parents, 1))
        shape = canonical_shape(parents)
        assert shape in remaining
        group = groups.setdefault(shape, (parents, set()))
        assert group[0] == parents
        child, denominator = e["child"], e["denominator"]
        assert type(child) is int and 1 <= child <= 7 and parents[child - 1] == 0
        assert type(denominator) is int and Fraction(1, denominator) >= ROOT_NORM_GAP
        assert child not in group[1]
        group[1].add(child)
        count = verify_tree(parents, e["proof"], shortest=True, root_gap=(child, denominator))
        print(f"Tree {tuple(parents)}, child {child}: squared norm < 1 - 1/{denominator}")
        print(f"  Verified {count} exact matrix inequalities")

    assert set(groups) == remaining
    for parents, checked in groups.values():
        assert checked == {j for j, p in enumerate(parents, 1) if p == 0}
    print(f"All nonroot squared norms are strictly below {1 - ROOT_NORM_GAP}")
    print(f"Stable-face asymmetry is below 3 by at least {PYRAMID_GAP}")


if __name__ == "__main__":
    main()
