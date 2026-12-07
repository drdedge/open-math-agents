"""Verify exact eight-face blocker-tree exclusions using rational arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import cache
import json
from pathlib import Path

N = 8
BASIS = [tuple(int(i == j) for j in range(N)) for i in range(N)]


def canonical_shape(parents):
    def at(i):
        children = sorted(at(j) for j, p in enumerate(parents, 1) if p == i)
        return "(" + "".join(children) + ")"

    return at(0)


@cache
def forests(size):
    if size == 0:
        return {()}
    return {
        tuple(sorted((tree, *rest)))
        for top_size in range(1, size + 1)
        for tree in shapes(top_size)
        for rest in forests(size - top_size)
    }


@cache
def shapes(size):
    return {"(" + "".join(forest) + ")" for forest in forests(size - 1)}


def height(shape):
    depth = 0
    maximum = 0
    for token in shape:
        depth += 1 if token == "(" else -1
        maximum = max(maximum, depth)
    return maximum - 1


def symmetric_form(a, b):
    return tuple(tuple(a[i] * b[j] + b[i] * a[j] for j in range(N)) for i in range(N))


def positive_definite(matrix):
    # Schur complement in reverse order, using exact rational arithmetic.
    for k in range(N - 1, -1, -1):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k):
            for j in range(i, k):
                delta = Fraction(matrix[i][k] * matrix[j][k], pivot)
                matrix[i][j] -= delta
                matrix[j][i] = matrix[i][j]
    return True


def verify_tree(parents, certificate, shortest=False, ratio=(3, 1), tighten=None,
                root_gap=None, extra_forms=()):
    start = []
    numerator, denominator = ratio
    assert type(numerator) is int and type(denominator) is int
    assert numerator >= denominator > 0
    for i, p in enumerate(parents, 1):
        difference = tuple(x - y for x, y in zip(BASIS[p], BASIS[i], strict=True))
        start.append(symmetric_form(BASIS[i], difference))

    if shortest:
        depths = [0]
        for p in parents:
            depths.append(depths[p] + 1)
        for i, p in enumerate(parents, 1):
            for j, depth in enumerate(depths):
                if depth < depths[i] - 1:
                    # A blocker here would shorten the path from i to the root.
                    a, b = BASIS[i], BASIS[j]
                elif depth == depths[i] - 1 and j != p:
                    # Choose the parent maximizing the dot product in this layer.
                    a, b = BASIS[p], BASIS[j]
                else:
                    continue
                start.append(symmetric_form(BASIS[i], tuple(x - y for x, y in zip(a, b, strict=True))))

    if root_gap is not None:
        child, denominator = root_gap
        a, b = BASIS[child], BASIS[0]
        start.append(tuple(
            tuple(denominator * a[i] * a[j] - (denominator - 1) * b[i] * b[j] for j in range(N))
            for i in range(N)
        ))
    start.extend(extra_forms)

    def visit(node, forms):
        if isinstance(node, list):
            assert len(node) == len(forms)
            assert all(type(w) is int and w >= 0 for w in node)
            matrix = [
                [-sum(weight * h[i][j] for weight, h in zip(node, forms, strict=True))
                 for j in range(N)]
                for i in range(N)
            ]
            assert positive_definite(matrix), "matrix does not separate"
            return 1

        index = node["i"]
        functional = node["w"]
        children = node["branches"]
        assert type(index) is int and 0 <= index < N
        assert len(functional) == N and all(type(v) is int for v in functional)
        assert len(children) == N

        leaves = 0
        num, den = ratio if tighten is None or index in tighten else (3, 1)
        for j, child in enumerate(children):
            direction = tuple(-den*a - num*b
                              for a, b in zip(BASIS[index], BASIS[j], strict=True))
            form = symmetric_form(functional, direction)
            leaves += visit(child, [*forms, form])
        return leaves

    return visit(certificate, start)


def main():
    all_shapes = shapes(N)
    assert len(all_shapes) == 115
    covered = set()
    with_shortest = 0
    count = 0
    entries = json.loads(Path(__file__).with_name("tree_certificates.json").read_text())
    for entry in entries:
        parents = entry["parents"]
        assert len(parents) == N - 1
        assert all(type(p) is int and 0 <= p < i for i, p in enumerate(parents, 1))
        shape = canonical_shape(parents)
        assert shape in all_shapes and shape not in covered
        covered.add(shape)
        shortest = entry.get("shortest", False)
        assert type(shortest) is bool
        count += verify_tree(parents, entry["proof"], shortest)
        with_shortest += shortest

    all_heights = Counter(map(height, all_shapes))
    covered_heights = Counter(map(height, covered))
    assert all(covered_heights[d] == all_heights[d] for d in range(1, 5))
    print(f"Verified {count:,} exact matrix inequalities")
    print(f"Excluded {len(covered)} of {len(all_shapes)} canonical eight-vertex rooted tree shapes")
    print(f"Excluded {len(covered) - with_shortest} shapes for arbitrary blocker choices")
    for depth in sorted(all_heights):
        print(f"Height {depth}: {covered_heights[depth]}/{all_heights[depth]} excluded")
    print(f"Remaining tree shapes: {len(all_shapes - covered)}")


if __name__ == "__main__":
    main()
