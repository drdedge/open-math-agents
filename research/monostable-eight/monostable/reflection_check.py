"""Check the nontrivial two-pair mirror case for the residual height-five tree."""

from fractions import Fraction
from itertools import combinations_with_replacement
import json
from pathlib import Path

from check_trees import BASIS, canonical_shape, shapes, symmetric_form, verify_tree
from root_gap_check import ROOT_NORM_GAP


def difference(a, b):
    return tuple(x - y for x, y in zip(a, b, strict=True))


def subtract_form(a, b):
    return tuple(difference(x, y) for x, y in zip(a, b, strict=True))


def verify_reflection(error):
    root = Path(__file__).resolve().parent
    parents = (0, 0, 1, 2, 3, 5, 6)
    assert canonical_shape(parents) in shapes(8)
    mirror = (0, 2, 1, 4, 3, 5, 6, 7)
    center = symmetric_form(BASIS[0], BASIS[0])
    allowance = tuple(tuple(-error * x for x in row) for row in center)
    extra = []
    for i, j in combinations_with_replacement(range(8), 2):
        image = tuple(sorted((mirror[i], mirror[j])))
        if (i, j) < image:
            a = symmetric_form(BASIS[i], BASIS[j])
            b = symmetric_form(*(BASIS[k] for k in image))
            extra.extend(subtract_form(subtract_form(left, right), allowance)
                         for left, right in ((a, b), (b, a)))
    for i in range(1, 8):
        lateral = symmetric_form(BASIS[i], BASIS[i])
        num, den = ROOT_NORM_GAP.numerator, ROOT_NORM_GAP.denominator
        extra.append(tuple(tuple((den - num) * x - den * y for x, y in zip(a, b, strict=True))
                           for a, b in zip(center, lateral, strict=True)))
    first = difference(BASIS[1], BASIS[2])
    second = difference(BASIS[3], BASIS[4])
    spread = subtract_form(symmetric_form(first, first), symmetric_form(second, second))
    extra.append(subtract_form(spread, allowance))
    certificate = json.loads((root / "reflection_certificate.json").read_text())
    return verify_tree(parents, certificate, shortest=True, extra_forms=extra)


def main():
    error = Fraction(1, 1000)
    leaves = verify_reflection(error)
    print(f"Verified {leaves} exact matrix inequalities with reflection error at most {error}")


if __name__ == "__main__":
    main()
