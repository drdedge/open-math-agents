"""Enumerate padded all-source primal witnesses from exactly replayed seeds."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT), str(ROOT / "eleven-face")]
from root_leaf_reduction import leaf_deletions
from verify import trees

def verified_ids(folder, script, expression):
    # Separate processes keep the size-specific Gram checkers independent.
    directory = ROOT / folder
    program = ("import json,runpy,sys;sys.path.insert(0,sys.argv[1]);"
               "v=runpy.run_path(sys.argv[2]);print(json.dumps(sorted(" + expression + ")))")
    result = subprocess.run([sys.executable, "-IBS", "-c", program, str(directory),
                             str(directory / script)], capture_output=True, text=True)
    if result.returncode:
        raise RuntimeError(result.stderr or result.stdout)
    return set(json.loads(result.stdout.splitlines()[-1]))


def parent_array(tree):
    parents = []
    def visit(t, i):
        for child in t:
            parents.append(i)
            visit(child, len(parents))
    visit(tree, 0)
    return parents


def seeds(n, folder, script, expression):
    ids = verified_ids(folder, script, expression)
    targets = json.loads((ROOT / folder / "targets.json").read_text())
    for i in ids:
        assert targets[str(i)] == parent_array(trees(n)[i])
    return {trees(n)[i] for i in ids}


def twelve_seed():
    folder = ROOT / "twelve-two-centroid"
    sys.path.insert(0, str(folder))
    from mass_arc import verify as verify_common_mass
    tree = trees(12)[2503]
    parents = json.loads((folder / "targets.json").read_text())["2503"]
    assert parents == parent_array(tree)
    spec, weights = json.loads((folder / "arc-shared.json").read_text())["2503"]
    verify_common_mass(parents, spec, weights)
    return tree


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    ten = seeds(10, "ten-all-source", "verify_hierarchy.py", "v['block'] | v['planar']")
    eleven = seeds(11, "eleven-source-witnesses", "full_sources.py", "v['check']()")
    twelve = twelve_seed()
    assert (len(ten), len(eleven)) == (49,104)
    spec = importlib.util.spec_from_file_location("padding", ROOT / "ten-face/padding/replay.py")
    padding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(padding)
    archive = json.loads((ROOT / "pre-multiple-source-frontier.json").read_text())
    direct = {n:set() for n in (10,11,12,13)}
    for n, folder in [(11,"eleven-multiple-sources"),(12,"twelve-multiple-sources"),
                      (12,"twelve-branch-sources")]:
        for path in (ROOT / folder).glob("cert-*.json.gz"):
            direct[n].add(trees(n)[int(path.name.split("-")[1])])
    for n in (12,11,10):
        upper = direct[n+1]
        direct[n].update(x for t in upper for x in leaf_deletions(t))
        direct[n].update(t for t in trees(n) if padding.aug(t) & upper)
    current = {n:{trees(n)[i] for i in archive[str(n)]} - direct[n] for n in direct}
    # The pivot-tail replay in the joint sweep certifies these two exclusions.
    for index in (593, 1716):
        current[11].remove(trees(11)[index])
    feasible = ten
    totals = []
    for n in (10,11,12,13):
        if n > 10:
            leaf = {t for t in trees(n) if leaf_deletions(t) & feasible}
            split = {t for u in feasible for t in padding.aug(u)}
            feasible = leaf | split
            if n == 11:
                additional = sorted(i for i,t in enumerate(trees(n)) if t in eleven-feasible)
                assert len(additional) == 4
                print("additional eleven-face direct seeds", additional)
                feasible |= eleven
            if n == 12:
                assert twelve not in feasible
                feasible.add(twelve)
                print("additional twelve-face direct seed", 2503)
        intersection = feasible & current[n]
        totals.append(len(feasible))
        print(n, "faces, all-source feasible", len(feasible),
              "among open shapes", len(intersection), "of", len(current[n]))
        if n == 11:
            outside = [i for i,t in enumerate(trees(n)) if t in current[n]-feasible]
            assert len(current[n]) == 286 and len(outside) == 17 and not {593,1716}.intersection(outside)
            print("open eleven-face indices outside this witness census", outside)
        if n == 10:
            assert current[n] <= feasible
            assert {i for i,t in enumerate(trees(n)) if t in feasible-current[n]} == {112,113,324}
        else:
            assert feasible <= current[n]
    assert totals == [49,269,1161,4386]


if __name__ == "__main__":
    main()
