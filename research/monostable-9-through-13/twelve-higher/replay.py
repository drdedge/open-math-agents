"""Replay higher twelve-facet exclusions and feasible configurations using exact arithmetic."""
import gzip
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT_SWEEP = HERE.parent / "twelve-centroid"
TWO_SOURCE = HERE.parent / "twelve-two-centroid"
sys.path.insert(0, str(TWO_SOURCE))
from classify_full import forest, height, parents
from mass_arc import pointset, verify
from sections import exact_check, rows
from verify_cap import replay as verify_dual


def read_gzip(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions for exact replay.")
    targets = json.loads((ROOT_SWEEP / "targets.json").read_text())
    shapes = forest(11, 1)
    assert len(shapes) == 4766 and len(targets) == 2119
    assert all(parents(shapes[int(key)]) == tree for key, tree in targets.items())
    prior = set(json.loads((TWO_SOURCE / "one-column-closed.json").read_text()))
    assert len(prior) == 407

    duals = {"269": 4, "531": 3, "635": 3, "674": 3, "3152": 4}
    assert not prior.intersection(duals)
    for key, source in duals.items():
        path = ROOT_SWEEP / f"cert-{key}--1-0{source}.json.gz"
        proof = read_gzip(path)
        assert height(targets[key]) == 6 and proof["parents"] == targets[key]
        assert proof["labels"] == [0, source]
        verify_dual(path)

    witnesses = read_gzip(HERE / "common-mass.json.gz")
    assert not witnesses.keys() & (prior | duals.keys())
    assert Counter(height(targets[key]) for key in witnesses) == {8: 118, 9: 53, 10: 10, 11: 1}
    for key, (spec, weights) in witnesses.items():
        verify(targets[key], spec, weights)

    tall = {key for key, tree in targets.items() if height(tree) >= 9}
    assert len(tall) == 64 and tall <= witnesses.keys()
    dual_sections = read_gzip(HERE / "section-duals.json.gz")
    assert dual_sections.keys() == tall - {"4765"}
    labels = list(range(12))
    for key, (sources, proof) in dual_sections.items():
        assert sources == labels
        points = pointset(targets[key], witnesses[key][0])
        assert exact_check(points, labels, 2, proof) > 0

    tree = targets["4765"]
    spec = witnesses["4765"][0]
    assert tree == list(range(11)) and spec == {"edge_t": ["48/100"] * 11}
    values = list(map(Fraction, read_gzip(HERE / "path-section.json.gz")))
    count, constraints = rows(pointset(tree, spec), labels, 2)
    assert len(values) == count
    assert all(sum(values[j] * z for j, z in row.items()) >= rhs for row, rhs in constraints)
    print("5 height-six tree exclusions; 182 simultaneous common-mass witnesses.")
    print("63 height-nine and height-ten projections excluded by facet sections.")
    print("Height-eleven path 4765 satisfies all twelve facet-section source columns.")


if __name__ == "__main__":
    main()
