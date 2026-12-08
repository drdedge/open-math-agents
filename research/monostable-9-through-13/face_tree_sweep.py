"""Replay the dimension-independent angle and local path obstructions at 10–13 faces."""
import ast
from functools import cache
import json
import os
from pathlib import Path
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'eleven-face'))
import adaptive
from verify import paths,trees,verified_direct
import importlib.util
sys.path.insert(0,str(ROOT/'nine-weighted'))
from shape205 import verify as check_tilt,cosine
from fractions import Fraction

@cache
def projection(depth):
    return cosine(Fraction(180,depth+1))[1]**(depth+1)

def angular(tree,tilt):
    depths=[len(path) for path in paths(tree) if path]
    largest=sorted(map(projection,depths),reverse=True)
    if 3*(2*largest[0]+2*largest[1]+largest[2])<5:
        return True
    return max(depths)==5 and depths.count(4)==depths.count(5)==1 and 3*tilt<1

def verify_eleven_extension(excluded):
    import subprocess

    assert len(excluded) == 1546
    for index, filename in [(1232, 'replay.py'), (1336, 'replay_1336.py')]:
        receipt = subprocess.check_output([sys.executable, '-I', '-B',
            str(ROOT / 'eleven-angular-sources' / filename)], text=True)
        rows = [line for line in receipt.splitlines() if line.startswith('whole-tree exclusion ')]
        assert len(rows) == 1
        label, values = rows[0].removeprefix('whole-tree exclusion ').split(': ', 1)
        canonical = trees(11)[index]
        parents = []
        def visit(node, parent):
            for child in node:
                parents.append(parent)
                visit(child, len(parents))
        visit(canonical, 0)
        assert int(label) == index and ast.literal_eval(values) == parents
        assert canonical not in excluded
        excluded.add(canonical)
        print(receipt, end='', flush=True)
        print(f'11 faces: {len(excluded)} / {len(trees(11))} after angular source certificates.', flush=True)

def main():
    if not __debug__:raise RuntimeError('Use Python with assertions enabled.')
    os.chdir(ROOT/'eleven-face')
    direct=verified_direct()
    local=adaptive.load2()
    adaptive.generating=False
    adaptive.leaves=json.loads(Path('adaptive_weights.json').read_text())
    for key,v in adaptive.leaves.items():
        parents,checks=ast.literal_eval(key)
        assert adaptive.check_pd(adaptive.integer_matrix(parents,checks,v))
    tilt=check_tilt()
    # This existing map clones a root or splits one sibling among two copies
    # while preserving every original depth.
    spec=importlib.util.spec_from_file_location('padding',ROOT/'ten-face/padding/replay.py')
    padding=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(padding)
    proved={}

    for n,expected in ((10,719),(11,1842),(12,4766),(13,12486)):
        rooted=trees(n)
        assert len(rooted)==expected and len(set(rooted))==expected
        proved[n]=set()
        for t in rooted:
            if angular(t,tilt) or adaptive.solve3(local,t,direct):
                proved[n].add(t)
        print(f'{n} faces: {len(proved[n])} / {expected} rooted shapes excluded directly.',flush=True)
    for n in (12,11,10):
        for t in trees(n):
            if t not in proved[n] and padding.aug(t)&proved[n+1]:
                proved[n].add(t)
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} after weak padding.',flush=True)
    spec = importlib.util.spec_from_file_location('ten_centroid', ROOT / 'ten-centroid/verify_cap.py')
    ten_centroid = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(ten_centroid)
    folders = {10: 'ten-centroid', 11: 'eleven-centroid',
               12: 'twelve-centroid', 13: 'thirteen-centroid'}
    def tree_from_parents(parents):
        children = [[] for _ in range(len(parents) + 1)]
        for child, parent in enumerate(parents, 1):
            children[parent].append(child)
        def canonical(node):
            subtrees = [canonical(child) for child in children[node]]
            return tuple(sorted(subtrees, key=lambda tree: (sum(1 for _ in paths(tree)), tree)))
        return canonical(0)

    single_root_seeds = set()
    capped_seeds = set()
    for n, folder in folders.items():
        rooted = set(trees(n))
        model = ten_centroid.model_for_face_count(n)
        for certificate in sorted((ROOT / folder).glob('cert-*.json.gz')):
            tree = tree_from_parents(model.replay(certificate))
            assert tree in rooted
            proved[n].add(tree)
            capped_seeds.add(tree)
            if certificate.name.endswith("--1-0.json.gz"):
                single_root_seeds.add(tree)
        print(f'{n} faces: {len(proved[n])} / {len(rooted)} after capped centroid certificates.', flush=True)

    sys.path.insert(0, str(ROOT))
    import root_leaf_reduction
    import subprocess
    import gzip
    nine_parents = json.loads((ROOT / 'nine-moments/trees.json').read_text())
    for folder, checker, n in [('small-face','small-face/verify_cap.py',8),
                                ('nine-centroid-single','nine-capped-bary/verify.py',9)]:
        for certificate in sorted((ROOT / folder).glob('cert-*--1-0.json.gz')):
            subprocess.run([sys.executable, '-B', str(ROOT / checker), str(certificate)], check=True)
            index = int(certificate.name.split('-')[1])
            data = json.loads(gzip.decompress(certificate.read_bytes()))
            parents = data['parents'] if n == 8 else nine_parents[index]
            tree = tree_from_parents(parents)
            assert tree in trees(n)
            single_root_seeds.add(tree)
    candidates = {n: trees(n) for n in range(1, 14)}
    spec = importlib.util.spec_from_file_location('edge_nine', ROOT / 'edge-only-nine/check.py')
    edge_nine = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(edge_nine)
    catalog = edge_nine.catalog()
    edge_seeds = {tree_from_parents(catalog[i]) for i in edge_nine.verify_all()}
    assert edge_seeds <= set(trees(9))
    for n in range(4, 14):
        edge_seeds.update(t for t in trees(n) if angular(t, tilt))
    edge_closed = root_leaf_reduction.close(edge_seeds, candidates, projection, edge_only=True)
    for n in folders:
        print(f'{n} faces: {len(edge_closed.intersection(trees(n)))} trees excluded using parent edges and a root column.', flush=True)
    closed = root_leaf_reduction.close(single_root_seeds | edge_closed, candidates, projection)
    spec = importlib.util.spec_from_file_location('twelve_two', ROOT / 'twelve-two-centroid/replay.py')
    twelve_two = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(twelve_two)
    for parents in twelve_two.replay().values():
        tree = tree_from_parents(parents)
        proved[12].add(tree)
        capped_seeds.add(tree)
    print(f'12 faces: {len(proved[12])} / {len(trees(12))} after two-source exclusions.', flush=True)
    with_zero_leaves = root_leaf_reduction.zero_leaf_closure(capped_seeds | closed)
    for n in folders:
        proved[n].update(set(trees(n)) & with_zero_leaves)
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} after root leaf and support reductions.', flush=True)

    # These exclusions only use weak path comparisons and capped first moments.
    # Copying a normal introduces one new possible coefficient, set to zero.
    # A copied source inherits the original source's entire representation.
    for n in (12, 11, 10):
        for t in trees(n):
            if t not in proved[n] and padding.aug(t) & proved[n+1]:
                proved[n].add(t)
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} after capped centroid padding.', flush=True)

    rows = subprocess.check_output([sys.executable, '-I', '-B',
                                   str(ROOT / 'ten-gram-supports/verify_results.py')],
                                  text=True)
    line = rows.splitlines()[-1]
    assert line.startswith('Fully excluded trees ')
    finished = ast.literal_eval(line.removeprefix('Fully excluded trees '))
    table = json.loads((ROOT / 'ten-gram-supports/targets.json').read_text())
    for index in finished:
        tree = tree_from_parents(table[str(index)])
        assert tree in trees(10)
        proved[10].add(tree)
    print(f'10 faces: {len(proved[10])} / {len(trees(10))} after support-conditioned certificates.', flush=True)

    hierarchy = ROOT / 'ten-all-source'
    subprocess.run([sys.executable, '-B', 'verify_hierarchy.py'], cwd=hierarchy, check=True)
    for certificate in hierarchy.glob('cert-*.json.gz'):
        data = json.loads(gzip.decompress(certificate.read_bytes()))
        proved[10].add(tree_from_parents(data['parents']))
    print(f'10 faces: {len(proved[10])} / {len(trees(10))} after the all-source classification.', flush=True)

    frozen = json.loads((ROOT / 'ten-physical-roots/remaining-ten.json').read_text())
    assert len(frozen) == 49
    assert {tree_from_parents(row) for row in frozen} == set(trees(10)) - proved[10]

    # These normal witnesses certify the weaker all-source classification.
    # Compare them before adding physical facet-moment exclusions.
    for f in (ROOT / 'ten-gram-supports/planar-data').glob('*.json'):
        parents, _ = json.loads(f.read_bytes())
        assert tree_from_parents(parents) not in proved[10], f.name
    witness_ids = subprocess.check_output([sys.executable, '-I', '-B',
        str(ROOT / 'eleven-source-witnesses/full_sources.py')], text=True)
    feasible_eleven = ast.literal_eval(witness_ids.split(':', 1)[1].strip().split(' ', 1)[1])
    table = json.loads((ROOT / 'eleven-source-witnesses/targets.json').read_text())
    assert all(tree_from_parents(table[str(i)]) not in proved[11] for i in feasible_eleven)
    print(f'Cross-checked {len(feasible_eleven)} simultaneous eleven-source witnesses.', flush=True)

    # Replay the first-moment root and projection-order covering, followed by
    # the mixed physical moment exclusions for the eight remaining orders.
    subprocess.run([sys.executable, '-I', '-B', str(ROOT / 'ten-physical-roots/replay.py')],
                   check=True)
    mixed = subprocess.check_output([sys.executable, '-I', '-B',
                                    str(ROOT / 'ten-mixed-orders/replay.py')], text=True)
    print(mixed, end='', flush=True)
    rows = [line for line in mixed.splitlines() if line.startswith('new whole-tree exclusion: ')]
    assert len(rows) == 1
    parents_112 = ast.literal_eval(rows[0].removeprefix('new whole-tree exclusion: '))
    canonical_targets = json.loads((ROOT / 'ten-gram-supports/targets.json').read_text())
    assert parents_112 == canonical_targets['112']
    tree_112 = tree_from_parents(parents_112)
    assert tree_112 in trees(10) and tree_112 not in proved[10]
    proved[10].add(tree_112)
    print(f'10 faces: {len(proved[10])} / {len(trees(10))} after physical facet-moment certificates.', flush=True)

    extension = subprocess.check_output([sys.executable, '-I', '-B',
                                         str(ROOT / 'ten-quadratic-edge/replay.py')], text=True)
    print(extension, end='', flush=True)
    new_physical = set()
    for line in extension.splitlines():
        if not line.startswith('physical extension tree '):
            continue
        label, parent_text = line.removeprefix('physical extension tree ').split(': ', 1)
        parents = ast.literal_eval(parent_text)
        assert parents == canonical_targets[label]
        tree = tree_from_parents(parents)
        assert tree in trees(10) and tree not in proved[10] and tree not in new_physical
        new_physical.add(tree)
    assert new_physical == {tree_from_parents(canonical_targets[label]) for label in ('113','324')}
    proved[10].update(new_physical)
    print(f'10 faces: {len(proved[10])} / {len(trees(10))} after additional physical tree certificates.', flush=True)

    assert len(proved[10]) == 673 and len(trees(10)) - len(proved[10]) == 46

    verify_eleven_extension(proved[11])

    # Keep the earlier verified census available for replaying a new batch
    # of weak centroid certificates without repeating the geometry stages.
    if '--save-frontier' in sys.argv:
        frontier = {n: [i for i,t in enumerate(trees(n)) if t not in proved[n]]
                    for n in (10, 11, 12, 13)}
        (ROOT / 'pre-multiple-source-frontier.json').write_text(
            json.dumps(frontier, separators=(',', ':')) + '\n')
    from multiple_source_sweep import extend
    extend(proved, trees, padding.aug, ten_centroid.model_for_face_count)

    if '--save-ten' in sys.argv:
        def parents(tree):
            row = []
            def visit(t, parent):
                for child in t:
                    row.append(parent)
                    visit(child, len(row))
            visit(tree, 0)
            assert tree_from_parents(row) == tree
            return row
        remaining = [parents(t) for t in trees(10) if t not in proved[10]]
        (ROOT / 'remaining-ten.json').write_text(json.dumps(remaining, separators=(',', ':')) + '\n')

if __name__=='__main__':main()
