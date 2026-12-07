"""Emit a bounded affine facet-balance relaxation for one remaining tree."""

import argparse
from itertools import combinations

from centroid_system import add, coordinates, determinant, dot, expression, times
from remaining_trees_check import WITNESSES


def exact_relaxation(parents, basis=None):
    out = ["(set-logic QF_NRA)"]
    a = coordinates("a", 8, out)
    b = coordinates("c", 8, out)

    def require(condition):
        out.append(f"(assert {condition})")

    def define(name, value):
        out.append(f"(define-fun {name} () Real {value})")

    weights = [f"w{i}" for i in range(8)]
    for w in weights:
        out.append(f"(declare-fun {w} () Real)")
        require(f"(and (> {w} 0) (<= {w} (/ 1 4)))")
    require(f"(= {add(*weights)} 1)")

    for i in range(8):
        for j in range(3):
            require(f"(and (<= (- 1) {a[i][j]}) (<= {a[i][j]} 1))")
            require(f"(and (<= (* (- 3) {weights[i]}) {b[i][j]}) (<= {b[i][j]} {weights[i]}))")
        for j in range(8):
            comparison = "=" if i == j else "<"
            require(f"({comparison} {dot(a[j], b[i])} {weights[i]})")

    bases = list(combinations(range(8), 3)) if basis is None else [basis]
    require(expression("or", (
        expression("and", (f"(= {a[i][k]} {int(j == k)})"
                           for j, i in enumerate(indices) for k in range(3)))
        for indices in bases
    )))
    for i in range(3):
        require(f"(= {add(*(b[j][i] for j in range(8)))} 0)")
        require(f"(= {add(*(times(weights[j], a[j][i]) for j in range(8)))} 0)")
        for k in range(3):
            total = add(*(times(a[j][i], b[j][k]) for j in range(8)))
            require(f"(= {total} (/ {int(i == k)} 3))")

    metric = (("g00", "g01", "g02"), ("g01", "g11", "g12"), ("g02", "g12", "g22"))
    for entries in ("g00", "g01", "g02", "g11", "g12", "g22"):
        out.append(f"(declare-fun {entries} () Real)")
    require("(= (+ g00 g11 g22) 1)")
    require("(> g00 0)")
    require("(> (- (* g00 g11) (* g01 g01)) 0)")
    require(f"(> {determinant(*metric)} 0)")
    for i in range(8):
        images = tuple(dot(row, a[i]) for row in metric)
        for j in range(i, 8):
            define(f"b{i}_{j}", dot(images, a[j]))

    def gram(i, j):
        return f"b{min(i, j)}_{max(i, j)}"

    depths = [0]
    for p in parents:
        depths.append(depths[p] + 1)
    for i, p in enumerate(parents, 1):
        require(f"(> {gram(i, p)} {gram(i, i)})")
        for j, d in enumerate(depths):
            if d < depths[i] - 1:
                require(f"(<= {gram(i, j)} {gram(i, i)})")
            elif d == depths[i] - 1 and j != p:
                require(f"(<= {gram(i, j)} {gram(i, p)})")
    return out


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("tree", type=int, choices=(1, 2, 3))
    parser.add_argument("--basis", nargs=3, type=int, choices=range(8))
    args = parser.parse_args()
    if args.basis is not None and args.basis != sorted(set(args.basis)):
        parser.error("--basis must list three different, increasing indices")
    parents = WITNESSES[args.tree - 1][0]
    print("\n".join(exact_relaxation(parents, args.basis)))
    print("(check-sat)")


if __name__ == "__main__":
    main()
