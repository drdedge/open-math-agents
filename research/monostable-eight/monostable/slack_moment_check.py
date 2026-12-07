"""Exact projected facet-slack moment constraints through degree three."""

from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement
import json
from math import factorial
from pathlib import Path

from face_slack_check import add, scale
from lift_check import Interval


def monomials(labels, degree):
    return [term for d in range(degree+1) for term in combinations_with_replacement(labels,d)]


@cache
def radial_weights(beta):
    """Coefficients for the volume moments in terms of three times boundary moments."""
    m = len(beta)
    coefficients = {}
    for d in range(m+1):
        weight = Fraction(factorial(d+2)*factorial(m-d), factorial(m+3))
        for subset in combinations(range(m),d):
            group = tuple(beta[k] for k in subset)
            coefficients[group] = coefficients.get(group,0) + weight
    return coefficients


def moment_system(normals, degree):
    assert len(normals) == 8 and all(len(u) == 2 for u in normals)
    assert degree in (2,3)
    groups = {term: [] for term in monomials(range(8),degree)}
    blocks = []
    count = 0
    for k in range(8):
        labels = tuple(i for i in range(8) if i != k)
        terms = monomials(labels,degree)
        block = dict(zip(terms,range(count,count+len(terms)),strict=True))
        for term,index in block.items():
            groups[term].append((k,index))
        blocks.append((labels,block))
        count += len(terms)
    totals = {term: {index: 1 for _,index in group} for term,group in groups.items()}
    equalities, inequalities = [], []
    for term in groups:
        if len(term) <= 1:
            equalities.append((totals[term],3))
        else:
            inequalities.append((totals[term],6*4**(len(term)-2)))
        gradients = [(i,radial_weights(term[:j]+term[j+1:])) for j,i in enumerate(term)]
        for coord in range(2):
            row = {index: normals[k][coord] for k,index in groups[term]}
            for i,weights in gradients:
                for beta,weight in weights.items():
                    row = add(row,scale(normals[i][coord]*weight,totals[beta]))
            equalities.append((row,0))

    for labels,block in blocks:
        inequalities.append(({block[()]: 1}, Fraction(3,4)))
        for factors in monomials(range(2*len(labels)),degree)[1:]:
            polynomial = {(): 1}
            for literal in factors:
                i = labels[literal % len(labels)]
                complement = literal >= len(labels)
                multiplied = {tuple(sorted((*term,i))): -x if complement else x for term,x in polynomial.items()}
                polynomial = add(scale(4,polynomial),multiplied) if complement else multiplied
            inequalities.append(({block[term]: -x for term,x in polynomial.items()},0))
    return equalities, inequalities, groups, count


def verify_point(normals, moments):
    eq,leq,_,count = moment_system(normals,2)
    assert len(moments) == count and all(x >= 0 for x in moments)
    assert all(sum(moments[i]*x for i,x in form.items()) == rhs for form,rhs in eq)
    assert all(sum(moments[i]*x for i,x in form.items()) <= rhs for form,rhs in leq)


def verify_box(normals, degree, radius, duals):
    boxes = [tuple(Interval(x-radius,x+radius) for x in row) for row in normals]
    eq,leq,groups,count = moment_system(boxes,degree)
    residual = [Interval.coerce(0) for _ in range(count)]
    upper = 0
    for j,(rows,weights) in enumerate(zip((eq,leq),duals,strict=True)):
        assert len(set(k for k,_ in weights)) == len(weights)
        for k,w in weights:
            assert type(k) is int and 0 <= k < len(rows) and type(w) is int
            if j:
                assert w >= 0
            row,rhs = rows[k]
            upper += w*rhs
            for i,x in row.items():
                residual[i] += w*x
    lower = 0
    for term,positions in groups.items():
        least = min(residual[i].lower for _,i in positions)
        lower += 3*least if len(term) <= 1 else 6*4**(len(term)-2)*min(0,least)
    assert lower > upper


def main():
    data = json.loads(Path(__file__).with_name("slack_moment_certificates.json").read_text())
    for case in data:
        normals = [tuple(Fraction(t) for t in a) for a in case["projection"]]
        if "quadratic_moments" in case:
            verify_point(normals,[Fraction(x) for x in case["quadratic_moments"]])
        radius = Fraction(case["radius"])
        assert radius > 0
        verify_box(normals,case["degree"],radius,case["multipliers"])
        print(f"{case['name']}: degree {case['degree']} moments exclude every lift in radius {radius}")


if __name__ == "__main__":
    main()
