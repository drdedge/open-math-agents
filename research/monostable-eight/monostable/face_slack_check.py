"""Recheck rational separating certificates for projected face-slack moments."""

from fractions import Fraction
from itertools import combinations
import json
from pathlib import Path

from lift_chambers_check import NORMALS
from lift_check import Interval, dot
from remaining_trees_check import WITNESSES
from section_covariance_check import CAP_TRIAL_HEIGHT_FIVE, WIDTH_WITNESS, feasible_point, width_bound
from separation_check import is_positive_definite


def add(*forms):
    result = {}
    for form in forms:
        for i, x in form.items():
            result[i] = result.get(i, 0) + x
    return result


def scale(factor, form):
    return {i: factor*x for i,x in form.items()}


def triangle(labels):
    return [(i,j) for j in labels for i in labels if i <= j]


def build(center, normals, radius, pure=False):
    equalities, inequalities, semidefinite = [], [], []
    blocks = []
    size = 0
    for k in range(8):
        labels = tuple(i for i in range(9) if i != k+1)
        pairs = triangle(labels)
        blocks.append(dict(zip(pairs, range(size, size+len(pairs)), strict=True)))
        size += len(pairs)
    covariance_indices = range(size, size+3)
    size += 3

    def element(k,i,j):
        position = blocks[k].get((i,j))
        return {} if position is None else {position: 1}

    def total(i,j):
        return add(*(element(k,i,j) for k in range(8)))

    def covariance(a,b):
        aa, ab, bb = a[0]*b[0], a[0]*b[1]+a[1]*b[0], a[1]*b[1]
        return dict(zip(covariance_indices, (aa,ab,bb), strict=True))

    equalities.append((total(0,0), 3))
    for i in range(1,9):
        equalities.append((total(0,i), 3))
        inequalities.append((total(i,i), 6))
    for i,j in triangle(range(9)):
        for r in range(2):
            rhs = (-normals[i-1][r] if i else 0) + (-normals[j-1][r] if j else 0)
            form = add(*(scale(normals[k][r], element(k,i,j)) for k in range(8)))
            equalities.append((form, rhs))
    for k, block in enumerate(blocks):
        mass = element(k,0,0)
        inequalities.append((mass, Fraction(3,4)))
        semidefinite.append([({position: 1}, 0) for position in block.values()])
        labels = [i for i in range(1,9) if i != k+1]
        for j in labels:
            first = element(k,0,j)
            inequalities.extend(((scale(-1,first), 0), (add(first,scale(-4,mass)), 0)))
            for i in labels:
                if i > j:
                    continue
                q, a, b = element(k,i,j), element(k,0,i), first
                inequalities.extend(((scale(-1,q), 0), (add(q,scale(-4,a)), 0)))
                if i != j:
                    inequalities.append((add(q,scale(-4,b)), 0))
                inequalities.append((add(scale(-1,q),scale(4,a),scale(4,b),scale(-16,mass)), 0))
    if pure:
        return equalities, inequalities, [], size-3
    semidefinite.append([({position: 1}, 0) for position in covariance_indices])
    semidefinite.append([(add(total(i+1,j+1),scale(-5,covariance(normals[i],normals[j]))), -3)
                         for i,j in triangle(range(8))])

    vertices = []
    for i,j in combinations(range(8),2):
        a,b = center[i],center[j]
        if a[0]*b[1] == a[1]*b[0]:
            continue
        point = feasible_point(center,(i,j),Fraction(1))
        if all(dot(point,n) <= 1 for n in center):
            vertices.append(point)
    inset = 1/(1+radius*max(sum(map(abs,x)) for x in vertices))
    vertices = [tuple(inset*x for x in p) for p in vertices]
    assert all(dot(a,p).upper <= 1 for a in normals for p in vertices)
    dirs = [(1,0),(0,1),*center, *((1,Fraction(j,4)) for j in range(-16,17)),
            *((Fraction(j,4),1) for j in range(-16,17))]
    for d in dirs:
        values = [dot(x,d) for x in vertices]
        a,b = -min(values),max(values)
        if min(a,b) > 0:
            limit = width_bound(min(a,3*b),min(b,3*a))
            inequalities.append((scale(-1,covariance(d,d)), -limit))
    for i,j in triangle(range(8)):
        d = tuple(-a-b for a,b in zip(normals[i], normals[j], strict=True))
        inequalities.append((scale(-1,total(i+1,j+1)), -max(dot(d,x).lower for x in vertices)))
    return equalities, inequalities, semidefinite, size


def max_abs(x):
    interval = Interval.coerce(x)
    return max(abs(interval.lower),abs(interval.upper))


def pure_residual_lower(coeffs):
    """A lower bound using the total expected mass in each slack moment."""
    groups = {key: [] for key in triangle(range(9))}
    at = 0
    for k in range(8):
        for pair in triangle(tuple(i for i in range(9) if i != k+1)):
            groups[pair].append(Interval.coerce(coeffs[at]).lower)
            at += 1
    assert at == len(coeffs)
    return sum(3*min(values) if i == 0 else 6*min(0,*values)
               for (i,j), values in groups.items())


def verify(center, evidence, radius, pure=False):
    normals = [tuple(Interval(x-radius,x+radius) for x in a) for a in center]

    def bounded_pair(a,b):
        det = a[0]*b[1] - a[1]*b[0]
        if det.lower <= 0 <= det.upper:
            return False
        inverse_row_norm = max(max_abs(a[i]/det)+max_abs(b[i]/det) for i in range(2))
        return Fraction(3,5)*inverse_row_norm**2 <= 12

    if not pure:
        assert any(bounded_pair(a,b) for a,b in combinations(normals,2))
    eq, leq, psd, size = build(center, normals, radius, pure)
    dual_eq, dual_leq, dual_psd = evidence
    assert all(type(x) is int for x in dual_eq)
    assert all(type(x) is int and x >= 0 for x in dual_leq)
    coeffs = [0]*size
    rhs = Interval.coerce(0)

    def combine(row, bound, weight):
        nonlocal rhs
        rhs += bound * weight
        for i,x in row.items():
            coeffs[i] += weight*x

    for rows, weights in ((eq,dual_eq),(leq,dual_leq)):
        for (row,b), w in zip(rows,weights,strict=True):
            combine(row,b,w)
    for block, dual in zip(psd,dual_psd,strict=True):
        assert all(len(row) == len(dual) for row in dual)
        assert all(type(x) is int for row in dual for x in row)
        assert all(dual[i][j] == dual[j][i] for i,j in triangle(range(len(dual))))
        assert is_positive_definite(dual)
        for (row,b), (i,j) in zip(block,triangle(range(len(dual))),strict=True):
            combine(scale(-1,row),b,dual[i][j]*(1 if i==j else 2))
    if pure:
        assert rhs.upper < pure_residual_lower(coeffs)
    else:
        assert rhs.upper + 12*sum(map(max_abs,coeffs)) < 0


def main():
    root = Path(__file__).resolve().parent
    data = json.loads((root / "face_slack_certificates.json").read_text())
    cases = [(f"orig{i}",raw,den) for i,(_,raw,den) in enumerate(WITNESSES)]
    cases.extend((("width7",WIDTH_WITNESS,10**9),("opt5",CAP_TRIAL_HEIGHT_FIVE,10**9),
                  ("hard6",NORMALS,10**9)))
    for (name, raw, scale_factor), denominator in zip(cases, (10**6,10**6,10**5,10**5,10**6,10**6), strict=True):
        radius = Fraction(1,denominator)
        verify([tuple(Fraction(x,scale_factor) for x in a[:2]) for a in raw],data[name],radius)
        print(f"Projected face-slack moments exclude every lift of {name} box of radius {radius}")
    certificates = json.loads((root / "pure_face_slack_certificates.json").read_text())
    for entry in certificates:
        normals = [tuple(Fraction(x) for x in row) for row in entry["normals"]]
        radius = Fraction(entry["radius"])
        assert len(normals) == 8 and all(len(a) == 2 for a in normals) and radius > 0
        verify(normals, entry["evidence"], radius, pure=True)
        print(f"Linear face-slack moments exclude the {entry['name']} box of radius {radius}")


if __name__ == "__main__":
    main()
