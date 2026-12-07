"""Exact short-arc order and margin checks for the height-six projection."""
from fractions import Fraction as F
from itertools import permutations


def arcs(order,i,j):
    for sign in (1,-1):
        pos = order.index(i)
        interior = []
        while order[(pos+sign)%8] != j:
            pos = (pos+sign)%8
            interior.append(order[pos])
        yield interior


def main():
    eps = F(1,28000)
    elongation = 40_000_000_000
    # Normalize in the axial scale first, then divide all coordinates by the
    # projected root norm. It is squared >= 1 - 9/elongation in the axial scale.
    removed2 = F(9,elongation-9)
    edge_error = removed2/4
    separation = F(99,100)*eps
    delta = F(2,5)*eps**2
    assert F(99,100)/(1-F(9,elongation)) < (1-delta)**2
    assert separation + edge_error < eps and delta < eps
    assert delta + edge_error < separation*(separation-delta)/2
    # With b the guaranteed projected disk radius, W^2/b^2 <= 9/ell.
    ratio = F(9,elongation)
    assert delta*(1-ratio/4) > 9*ratio/4
    chain = (0,1,3,4,5,6,7)
    parent = (None,0,0,1,3,4,5,6)
    depth = (0,1,1,2,3,4,5,6)
    for position in range(1,8):
        rank = chain[:position]+(2,)+chain[position:]
        good = set()
        for tail in permutations((0,1,2)):
            order = (3,4,5,6,7)+tail
            def possible(i,k):
                return rank.index(k)<rank.index(i) and depth[k]>=depth[i]-1
            if all(any(all(possible(i,k) for k in side) for side in arcs(order,i,parent[i]))
                   for i in range(1,8)):
                good.add(tail)
        expected = {(2,0,1)}
        if position == 1: expected.add((0,2,1))
        if position == 2: expected.add((0,1,2))
        assert good == expected
    print('Exactly three cyclic orders before covariance-ring exclusions')


if __name__ == '__main__':
    main()
