"""Check the endpoint bounds and enumerate the ten-label linear extensions."""
from fractions import Fraction
from itertools import permutations
from pathlib import Path
import json
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "rotational-rings"))
from strips_driver import bounds

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    million = 10**6
    assert bounds(144)[1]**5 < 347000 * million**4
    # cos(pi/4)^4 = 1/4; two 4-edge endpoints cannot carry the root column.
    assert 20 * 347000 + 7 * 250000 < 9 * million
    table = "".join("%d %d\n" % bounds(Fraction(k, 8)) for k in range(5761))
    with tempfile.TemporaryDirectory() as work:
        exe = Path(work) / "angle-envelope"
        subprocess.run(["c++", "-O3", "-ftrapv", "-std=c++17", here/"angular.cpp", "-o", exe], check=True)
        output = subprocess.check_output([exe], input=table, text=True)
    tree = (0, 1, 2, 3, 0, 5, 6, 7, 7)
    pairs = {(i, p) for i, p in enumerate(tree, 1)}
    for line in output.splitlines():
        a, rel, b, bound, less, threshold = line.split()
        assert rel == ">" and less == "<" and int(bound) < int(threshold) == 9*million
        pairs.add((int(b), int(a)))
        print(line)
    orders = set()
    for prefix in permutations((4, 8, 9)):
        for tail in permutations((1, 2, 3, 5, 6, 7)):
            order = (*prefix, *tail, 0)
            if all(order.index(i) < order.index(j) for i, j in pairs):
                orders.add(order)
    assert all(set(p[3:5]) == {3,7} for p in orders)
    assert len(orders) == 60
    print("60 full root projection orders satisfy the angular comparisons.")
    print("The fourth and fifth root projections have labels 3 and 7, in either order.")
    sys.path.insert(0, str(here.parent / "ten-physical-roots" / "ten-ranked"))
    import rank
    from geometry import geometry
    rank.base = lambda p: rank.forms(p, -1) + geometry(p)
    duals = json.loads((here / "order-duals.json").read_text())
    for key, dual in sorted(duals.items()):
        order = tuple(map(int, key))
        assert order.index(8) < order.index(9) and order in orders
        rows = rank.rows(tree, [((1,) + (0,)*9, order)])
        assert rank.verify(rows, dual)
        orders.remove(order)
        orders.remove(tuple(17-i if i in (8,9) else i for i in order))
        print(f"{key} and its sibling exchange excluded by a Gram certificate.")
    sys.path.insert(0, str(here.parent / "ten-physical-roots" / "model"))
    import edge_prefix
    last = tuple(map(int, "8947365210"))
    assert edge_prefix.trees[431] == tree
    model = edge_prefix.model(tree, last[0], [0, 4], last)
    assert edge_prefix.certify(model, edge_prefix.get(here / "dual-431-8947365210-04.gz"))
    orders.remove(last)
    orders.remove(tuple(17-i if i in (8,9) else i for i in last))
    print("8947365210 and its sibling exchange excluded by the physical mass model.")
    levels = [{4,8,9}, {3,7}, {2,6}, {1,5}, {0}]
    for p in orders:
        assert [set(p[:3]),set(p[3:5]),set(p[5:7]),set(p[7:9]),{p[9]}] == levels
    canonical = sorted("".join(map(str,p)) for p in orders if p.index(8)<p.index(9))
    assert len(orders)==48 and len(canonical)==24
    print("48 full orders remain, or 24 up to sibling exchange:", " ".join(canonical))

if __name__ == "__main__":
    main()
