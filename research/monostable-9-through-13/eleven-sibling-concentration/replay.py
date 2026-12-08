"""Exact replay of a conditional eleven-face leaf concentration theorem."""
import importlib.util
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def module(name, path):
    spec = importlib.util.spec_from_file_location(name, ROOT / path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def product(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i+j] += x*y
    return out


def verify_all():
    tilt = module("tilt", "ten-395-azimuth/replay.py")
    tilt.main()
    D = [1, 0, 2, 0, 1]
    N = [-1, -2, 6, 2, -1]
    D2 = product(D, D)
    D3 = product(D2, D)
    lo, hi = F(11180, 10000), F(11181, 10000)
    assert lo**2 < F(5, 4) < hi**2
    coeff = [2*lo*x/125 for x in D3]
    for i, x in enumerate(D2):
        coeff[i] += F(2, 3)*x
    for i in range(len(D)):
        coeff[i] -= hi*D[i] + N[i]
    tilt.positive_on_unit_interval(coeff, 20)
    mass = F(341, 456)
    assert F(2, 125) / (1 - F(10, 27)/mass) < F(9, 50)**2

    enum = module("canonical", "eleven-face/verify.py")
    indices = []
    for index, tree in enumerate(enum.trees(11)):
        depths = [len(path) for path in enum.paths(tree)]
        if (max(depths) == 5 and depths.count(3) == 1 and
                depths.count(4) == 1 and depths.count(5) >= 3):
            indices.append(index)
    assert indices == [111, 215, 277, 349, 477, 539, 699, 819, 881, 942, 1167, 1229, 1389, 1794]
    return indices


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    print("Sibling concentration and pair separation verified on", verify_all())
