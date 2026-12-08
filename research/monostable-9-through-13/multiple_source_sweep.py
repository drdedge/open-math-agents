"""Verify additional unconditioned source certificates and their downward consequences."""
import ast
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
from root_leaf_reduction import leaf_deletions


def parent_array(tree):
    result = []
    def visit(node, index):
        for child in node:
            result.append(index)
            visit(child, len(result))
    visit(tree, 0)
    return result


def extend(proved, trees, augment, model_for_face_count):
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    baseline = {10: 673, 11: 1548, 12: 3147, 13: 5735}
    assert all(len(proved[n]) == count for n, count in baseline.items())

    # Only these direct proofs use the unconditioned capped hypotheses.
    # They can be transferred even to reductions of an already known case.
    seeds = {10: set(), 11: set(), 12: set()}
    for n, directory, required in [
        (11, 'eleven-multiple-sources', {1234, 1375, 1385, 1392, 1398, 1792}),
        (12, 'twelve-multiple-sources', {213, 252, 3026, 3027, 3032, 3033, 3034, 3035, 3139, 3195, 3440, 3457}),
        (12, 'twelve-branch-sources', {
            2970, 2971, 3009, 3010, 3015, 3061, 3113, 3114, 3119, 3130, 3131,
            3136, 3137, 3138, 3175, 3176, 3177, 3185, 3186, 3193, 3194, 3431,
            3432, 3437, 3439, 3454, 3456,
        }),
    ]:
        model = model_for_face_count(n)
        proofs = sorted((ROOT / directory).glob('cert-*.json.gz'))
        indices = set()
        earlier = seeds[n].copy()
        for proof in proofs:
            # A filename contains --1 for the unconditioned root projection.
            match = re.fullmatch(r'cert-(\d+)--1-(\d+(?:_\d+)*)\.json\.gz', proof.name)
            assert match is not None, proof
            index = int(match[1])
            assert index not in indices
            indices.add(index)
            labels = list(map(int, match[2].split('_')))
            assert len(labels) == len(set(labels)) and labels[0] == 0
            assert all(0 <= h < n for h in labels)
            tree = trees(n)[index]
            assert model.replay(proof) == parent_array(tree)
            seeds[n].add(tree)
        assert indices == required
        added = [i for i, t in enumerate(trees(n)) if t in seeds[n] - proved[n] - earlier]
        print(f'{n} faces: additional direct original-model exclusions {added}', flush=True)

    for n in (12, 11, 10):
        if n < 12:
            upper = seeds[n+1]
            inherited = {s for t in upper for s in leaf_deletions(t)}
            inherited.update(t for t in trees(n) if augment(t) & upper)
            added = [i for i, t in enumerate(trees(n)) if t in inherited - proved[n] - seeds[n]]
            print(f'{n} faces: additional exclusions by deletion or sibling padding {added}', flush=True)
            seeds[n].update(inherited)
        proved[n].update(seeds[n])
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} after additional source certificates and transfers.', flush=True)

    assert {n: len(proved[n]) for n in baseline} == {10: 673, 11: 1554, 12: 3186, 13: 5735}

    # Check the geometric tail proofs separately from ordinary lifted-source duals.
    output = subprocess.check_output(
        [sys.executable, '-IB', str(ROOT / 'eleven-pivot-tail/replay.py')], text=True)
    pivot_shapes = set()
    for line in output.splitlines():
        match = re.fullmatch(r'whole-tree exclusion (\d+): (\[.*\])', line)
        if match:
            tree = trees(11)[int(match[1])]
            assert ast.literal_eval(match[2]) == parent_array(tree)
            assert tree not in pivot_shapes and tree not in proved[11]
            pivot_shapes.add(tree)
    assert pivot_shapes == {trees(11)[i] for i in (593, 1716)}
    proved[11].update(pivot_shapes)
    print(output, end='')
    smaller = {s for tree in pivot_shapes for s in leaf_deletions(tree)}
    smaller.update(t for t in trees(10) if augment(t) & pivot_shapes)
    assert smaller <= proved[10]
    print('11 faces: 1556 / 1842 after tilted tail exclusions; all ten-face reductions already excluded.', flush=True)

    family_dir = ROOT / 'pivot-tail-families'
    program = ("import json,sys;sys.path.insert(0,sys.argv[1]);import replay;"
               "print(json.dumps({n:sorted(v) for n,v in replay.verify_all().items()}))")
    output = subprocess.check_output([sys.executable, '-IBS', '-c', program, str(family_dir)], text=True)
    index_sets = json.loads(output.splitlines()[-1])
    recorded = json.loads((family_dir / 'new-since-8ba99c6.json').read_text())
    certified = {}
    for n in range(10,14):
        indices = index_sets[str(n)]
        assert indices == sorted(set(indices))
        assert all(type(i) is int and 0 <= i < len(trees(n)) for i in indices)
        certified[n] = {trees(n)[i] for i in indices}
        new_indices = [i for i in indices if trees(n)[i] not in proved[n]]
        assert new_indices == recorded[str(n)]
        print(f'{n} faces: pivot-tail families certify {len(indices)} trees, including {len(new_indices)} new exclusions.')
        proved[n].update(certified[n])

    output = subprocess.check_output([sys.executable, '-IBS', str(ROOT / 'eleven-subtree-projection/replay.py')], text=True)
    tree = trees(11)[1657]
    assert tree not in proved[11]
    assert output.splitlines()[-1] == f'whole-tree exclusion 1657: {parent_array(tree)}'
    print(output, end='')
    certified[11].add(tree)
    proved[11].add(tree)
    for n in (12,11,10):
        inherited = {s for t in certified[n+1] for s in leaf_deletions(t)}
        inherited.update(t for t in trees(n) if augment(t) & certified[n+1])
        assert inherited <= proved[n]
        certified[n].update(inherited)
    for n in range(10,14):
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} excluded after subtree projections and reductions.', flush=True)

    for folder, stage in [('anchored-projection-families','anchored projection'),
                          ('thirteen-pivot-root-leaves','root-leaf compression'),
                          ('pivot-sibling-compression','sibling variance compression'),
                          ('thirteen-sibling-gram','root-column sibling reduction'),
                          ('capped-anchor-tilt','capped tilt')]:
        output = subprocess.check_output([sys.executable, '-IBS', '-c', program,
                                         str(ROOT / folder)], text=True)
        index_sets = json.loads(output.splitlines()[-1])
        certified = {}
        expected_additions = (json.loads((ROOT/folder/'new-indices.json').read_text())
                              if folder == 'capped-anchor-tilt' else None)
        for n in range(10,14):
            indices = index_sets[str(n)]
            assert indices == sorted(set(indices))
            assert all(type(i) is int and 0 <= i < len(trees(n)) for i in indices)
            certified[n] = {trees(n)[i] for i in indices}
            added = certified[n] - proved[n]
            if expected_additions is not None:
                assert [i for i in indices if trees(n)[i] in added] == expected_additions[str(n)]
            proved[n].update(certified[n])
            print(f'{n} faces: {len(added)} new {stage} exclusions.')
        for n in (12,11,10):
            inherited = {s for t in certified[n+1] for s in leaf_deletions(t)}
            inherited.update(t for t in trees(n) if augment(t) & certified[n+1])
            new = inherited - proved[n]
            if expected_additions is not None:
                assert not new
            if new:
                indices = [i for i,t in enumerate(trees(n)) if t in new]
                print(f'{n} faces: new reductions from {stage} {indices}.')
            proved[n].update(inherited)
            certified[n].update(inherited)
        for n in range(10,14):
            print(f'{n} faces: {len(proved[n])} / {len(trees(n))} excluded after {stage}s and reductions.',flush=True)

    assert {n:len(proved[n]) for n in range(10,14)} == {10:673,11:1557,12:3438,13:7167}


if __name__ == '__main__':
    import importlib.util
    import json

    sys.path.insert(0, str(ROOT / 'eleven-face'))
    from verify import trees
    sys.path.insert(0, str(ROOT / 'ten-centroid'))
    from verify_cap import model_for_face_count

    spec = importlib.util.spec_from_file_location('padding', ROOT / 'ten-face/padding/replay.py')
    padding = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(padding)
    archive = json.loads((ROOT / 'pre-multiple-source-frontier.json').read_text())
    proved = {}
    for n in (10, 11, 12, 13):
        remaining = archive[str(n)]
        assert remaining == sorted(set(remaining))
        assert all(type(i) is int and 0 <= i < len(trees(n)) for i in remaining)
        proved[n] = set(trees(n)) - {trees(n)[i] for i in remaining}
    extend(proved, trees, padding.aug, model_for_face_count)

    if '--open-indices' in sys.argv:
        print(json.dumps({n:[i for i,t in enumerate(trees(n)) if t not in proved[n]]
                          for n in sorted(proved)}, separators=(',', ':')))
