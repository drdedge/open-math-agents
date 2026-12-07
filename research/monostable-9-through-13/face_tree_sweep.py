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
    rooted_ten = set(trees(10))
    for certificate in sorted((ROOT / 'ten-centroid').glob('cert-*.json.gz')):
        parents = ten_centroid.replay(certificate)
        children = [[] for _ in range(10)]
        for child, parent in enumerate(parents, 1):
            children[parent].append(child)

        def canonical(node):
            subtrees = [canonical(child) for child in children[node]]
            return tuple(sorted(subtrees, key=lambda tree: (sum(1 for _ in paths(tree)), tree)))

        tree = canonical(0)
        assert tree in rooted_ten
        proved[10].add(tree)
    print(f'10 faces: {len(proved[10])} / {len(rooted_ten)} after capped centroid certificates.', flush=True)

if __name__=='__main__':main()
