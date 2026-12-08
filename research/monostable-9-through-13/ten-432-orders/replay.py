"""Verify the tree-432 baseline and physical facet moment exclusions."""
import gzip
import json
import sys
from functools import cache
from itertools import permutations
from pathlib import Path

here = Path(__file__).resolve().parent
model_root = here.parent / "ten-physical-roots"
sys.path.insert(0, str(model_root / "model"))
import edge_prefix
sys.path.insert(0, str(model_root / "ten-ranked"))
import rank
from geometry import geometry

def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))

def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree = edge_prefix.trees[432]
    assert tree == (0,1,2,3,0,5,6,7,8)
    rank.base = cache(lambda p: rank.forms(p, -1) + geometry(p))
    old = read(here / "georank-432-1000000000.gz")
    root = (1,) + (0,) * 9
    for prefix, dual in old.items():
        assert rank.verify(rank.rows(tree, [(root, tuple(map(int, prefix)))]), dual)
    left = {''.join(p) for p in permutations('0123456789', 4)
            if not any(''.join(p[:n]) in old for n in range(5))}
    assert len(left) == 17
    print(f"Earlier Gram certificates leave {len(left)} four-label prefixes.")
    for path in sorted(here.glob("dual-*.gz")):
        _, shape, prefix, labels = path.stem.split("-")
        assert shape == "432" and prefix in left and labels == "09"
        order = tuple(map(int, prefix))
        model = edge_prefix.model(tree, order[0], [0, 9], order)
        assert edge_prefix.certify(model, read(path))
        left.remove(prefix)
        print(f"{prefix} excluded by the physical mass and edge inequalities.")
    assert all(not prefix.startswith("983") for prefix in left)
    print(f"{len(left)} remaining four-label prefixes:", " ".join(sorted(left)))

if __name__ == "__main__":
    main()
