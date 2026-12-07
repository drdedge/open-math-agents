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
    for n, folder in folders.items():
        rooted = set(trees(n))
        model = ten_centroid.model_for_face_count(n)
        for certificate in sorted((ROOT / folder).glob('cert-*.json.gz')):
            tree = tree_from_parents(model.replay(certificate))
            assert tree in rooted
            proved[n].add(tree)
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
    closed = root_leaf_reduction.close(single_root_seeds, {n: trees(n) for n in range(8,14)})
    for n in folders:
        proved[n].update(set(trees(n)) & closed)
        print(f'{n} faces: {len(proved[n])} / {len(trees(n))} after reduction of repeated leaves.', flush=True)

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

if __name__=='__main__':main()
