"""Propagate exact capped scalar representations in at most three dimensions."""
import importlib.util
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def census():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    base = load("all_source_padding", ROOT / "ordinary-source-padding/replay.py")
    planar = base.seeds(10, "ten-all-source", "verify_hierarchy.py", "v['planar']")
    spatial = load("spatial_seed_check", ROOT / "ten-gram-supports/verify_space.py")
    ten = set(planar)
    for i in (545,546,547):
        tree = base.trees(10)[i]
        p,A = json.loads((ROOT / "ten-gram-supports/space-data" / f"{i}.json").read_text())
        assert p == base.parent_array(tree)
        assert tree not in ten
        spatial.check(p,A)
        ten.add(tree)
    remaining = set(json.loads((ROOT / "pre-multiple-source-frontier.json").read_text())["10"])
    assert len(planar)==42 and len(ten)==45
    assert remaining-{i for i,t in enumerate(base.trees(10)) if t in ten}=={575,651,690,714}
    eleven = base.seeds(11, "eleven-source-witnesses", "full_sources.py", "v['check']()")
    twelve = base.twelve_seed()
    padding = load("sibling_splits", ROOT/"ten-face/padding/replay.py")
    result = {}
    feasible = ten
    for n in range(10,14):
        if n>10:
            added_leaves = {t for t in base.trees(n) if base.leaf_deletions(t) & feasible}
            split_vertices = {t for old in feasible for t in padding.aug(old)}
            feasible = added_leaves | split_vertices
            if n==11:
                feasible |= eleven
            if n==12:
                feasible.add(twelve)
        result[n] = {i for i,t in enumerate(base.trees(n)) if t in feasible}
        print(n, "faces with exact scalar capped witnesses", len(result[n]))
    assert [len(result[n]) for n in range(10,14)]==[45,257,1129,4307]
    return result


if __name__ == "__main__":
    census()
