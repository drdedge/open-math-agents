"""Verify additional unconditioned source certificates and their downward consequences."""
from pathlib import Path
import re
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
    ]:
        model = model_for_face_count(n)
        proofs = sorted((ROOT / directory).glob('cert-*.json.gz'))
        indices = set()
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
        added = [i for i, t in enumerate(trees(n)) if t in seeds[n] - proved[n]]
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

    assert {n: len(proved[n]) for n in baseline} == {10: 673, 11: 1554, 12: 3159, 13: 5735}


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
