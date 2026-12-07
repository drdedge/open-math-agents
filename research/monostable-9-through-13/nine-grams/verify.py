"""Verify exact nine-face blocker-tree exclusions using rational arithmetic."""

from collections import Counter
from fractions import Fraction
from functools import cache
import gzip
import json
from pathlib import Path

N = 9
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
    # Fraction-free symmetric elimination, with each pivot a leading principal minor.
    previous=1
    for k in range(N):
        pivot=matrix[k][k]
        if pivot<=0:return False
        for i in range(k+1,N):
            for j in range(i,N):
                q,r=divmod(pivot*matrix[i][j]-matrix[i][k]*matrix[k][j],previous)
                assert r==0
                matrix[i][j]=matrix[j][i]=q
        previous=pivot
    return True


def verify_tree(parents, certificate, shortest=False, ratio=(3, 1), tighten=None,
                root_gap=None, extra_forms=(), mode="plain"):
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

    def visit(node, forms, depth=0):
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
        omit=node.get("omit",False)
        assert type(omit) is bool

        leaves = 0
        num, den = ratio if tighten is None or index in tighten else (3, 1)
        for j, child in enumerate(children):
            if omit and j==index:
                assert child is None
                continue
            direction = tuple(-den*a - num*b
                              for a, b in zip(BASIS[index], BASIS[j], strict=True))
            form = symmetric_form(functional, direction)
            ordered = []
            if (mode=="mixed" and node.get("min",False)) or mode == "min" or (mode == "root_min" and depth == 0):
                for k in range(N):
                    if k != j:
                        difference = tuple(a-b for a,b in zip(BASIS[k], BASIS[j]))
                        ordered.append(symmetric_form(functional, difference))
            leaves += visit(child, [*forms, form, *ordered], depth+1)
        return leaves

    return visit(certificate, start)


def main():
    all_shapes = shapes(N)
    assert len(all_shapes) == 286
    covered = set()
    with gzip.open(Path(__file__).with_name("nine.json.gz"),"rt") as stream:
        entries=json.load(stream)
    leaves=0
    for row in entries:
        parents=row["parents"]
        assert len(parents)==N-1 and all(type(p) is int and 0<=p<i for i,p in enumerate(parents,1))
        shape=canonical_shape(parents)
        assert shape in all_shapes and shape not in covered
        mode=row["mode"]
        assert mode in ("plain","min","root_min","mixed")
        leaves+=verify_tree(parents,row["proof"],True,mode=mode)
        covered.add(shape)
    for d in range(1,N):
        print("height",d,sum(height(s)==d for s in covered),"/",sum(height(s)==d for s in all_shapes))
    print(len(covered),"/",len(all_shapes),"shapes,",leaves,"exact leaves")
if __name__ == "__main__":
    main()
