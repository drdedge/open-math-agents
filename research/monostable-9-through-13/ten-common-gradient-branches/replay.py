"""Exact replay for minimum-support branches with common-gradient constraints."""

from pathlib import Path
import gzip
import json
import sys

if not __debug__:
    raise RuntimeError("Certificate replay requires assertions")

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "ten-physical-roots" / "model"))
import focused
from cov import raw
from primitives import forms


def model(tree, support, third):
    parents = focused.trees[tree]
    assert third in (6, 7)
    assert 0 <= support < 10
    sources = (0, 2, 3, third)
    packed_size = 55
    n = packed_size
    equalities = []
    inequalities = []
    cones = []
    gram = [focused.coord(t) for t in range(packed_size)]
    shape = []
    for form in forms(parents, support):
        shape.append({t: v * (1 + (a != b))
                      for t, (v, (a, b)) in enumerate(zip(form, focused.pairs)) if v})

    def fresh():
        nonlocal n
        matrix = [focused.coord(n + t) for t in range(packed_size)]
        n += packed_size
        return matrix

    def combine(*terms):
        return [raw(*[(scale, matrix[t]) for scale, matrix in terms])
                for t in range(packed_size)]

    def positive(matrix):
        cones.append((10, matrix))
        for form in shape:
            inequalities.append(raw(*[(scale, matrix[t]) for t, scale in form.items()]))

    inequalities.extend(shape)
    groups = {}
    for source in (-1, *sources):
        cells = {}
        for column in range(10):
            if column == source:
                continue
            matrix = fresh()
            cells[column] = matrix
            positive(matrix)
            if source < 0:
                positive(combine((1, gram), (-4, matrix)))
            else:
                cone = groups[-1][column]
                positive(combine((10, gram), (-27, matrix)))
                positive(combine((4, cone), (-1, matrix)))
                inequalities.append(raw((16, gram[0]), (-25, cone[0]), (-25, matrix[0])))
        groups[source] = cells
        equalities.extend(combine((-1, gram), *[(1, matrix) for matrix in cells.values()]))
        for t in range(10):
            terms = [(1, gram[focused.col(t, source)])] if source >= 0 else []
            terms.extend((3 if source >= 0 else 1, matrix[focused.col(t, column)])
                         for column, matrix in cells.items())
            equalities.append(raw(*terms))

    for indices, denominator in [((0, 3), 3), ((0, 2, third), 9)]:
        common = {}
        for column in range(10):
            if column in indices:
                continue
            matrix = fresh()
            common[column] = matrix
            positive(matrix)
            for source in indices:
                positive(combine((1, groups[source][column]), (-1, matrix)))
        positive(combine((-1, gram), *[(denominator, matrix) for matrix in common.values()]))

        selector = {source: fresh() for source in indices[:-1]}
        selector[indices[-1]] = combine((1, gram), *[(-1, matrix) for matrix in selector.values()])
        for matrix in selector.values():
            positive(combine((64, matrix), (-27, gram)) if len(indices) == 2 else matrix)
        for t in range(10):
            terms = [(3, matrix[focused.col(t, column)]) for column, matrix in common.items()]
            terms.extend((1, matrix[focused.col(t, source)]) for source, matrix in selector.items())
            equalities.append(raw(*terms))

    paths = focused.B.paths(parents)
    rays = [(0, 0, 1), (0, support, -1)]
    rays.extend((i, parents[i - 1], 1) for i in range(1, 10)
                if all(len(path) < len(paths[i]) or i in path for path in paths))
    for a, column, sign in rays:
        for source in sources:
            t = focused.col(a, column)
            mu = groups[source][column][t] if column != source else {}
            cone = groups[-1][column]
            for u, v, w in [(3, -1, 1), (-3, 9, -1)]:
                inequalities.append(raw((u * sign, mu), (v * sign, cone[t]),
                                        (w * sign, cone[focused.col(a, source)])))
    return n, equalities, inequalities, [], cones


def main():
    cases = sorted(HERE.glob("gradient-*.json.gz"))
    assert cases
    for path in cases:
        tree, support, third = map(int, path.name.removesuffix(".json.gz").split("-")[1:])
        certificate = json.loads(gzip.decompress(path.read_bytes()))
        assert focused.certify(model(tree, support, third), certificate)
        print(f"tree {tree}: excluded root-minimum support {support}, third source {third}")
    for path in sorted((HERE / "baseline").glob("*.json.gz")):
        tree, support, third = map(int, path.name.removesuffix(".json.gz").split("-"))
        certificate = json.loads(gzip.decompress(path.read_bytes()))
        old_model = focused.model(focused.trees[tree], support, [0, 2, 3, third])
        assert focused.certify(old_model, certificate)
        print(f"tree {tree}: previous physical model alone also excludes support {support}")


if __name__ == "__main__":
    main()
