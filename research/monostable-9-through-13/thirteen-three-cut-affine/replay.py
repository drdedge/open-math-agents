"""Reconstruct each bistable primary cut and check its affine metric certificates."""
import ast
from functools import lru_cache
import importlib.util
import json
import lzma
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
SAMPLES = ROOT / 'thirteen-three-vertex-cuts'
spec = importlib.util.spec_from_file_location('primary_cut', SAMPLES / 'replay.py')
sample = importlib.util.module_from_spec(spec)
spec.loader.exec_module(sample)
sys.path[:0] = [str(ROOT / 'ten-affine-controls'), str(ROOT / 'twelve-affine')]
import proof_core
import certify


@lru_cache(maxsize=None)
def source(deleted):
    normals = [n for i,n in enumerate(sample.N) if i not in deleted]
    offsets = [sample.dot(n,n) for n in normals]
    vertices, _, _ = sample.vertex_cuts.geom(normals, offsets)
    incident = list(vertices.values())
    assert len(incident) == 20
    adjacent = [{j for j in range(20) if i != j and len(incident[i] & incident[j]) == 2}
                for i in range(20)]
    return normals, offsets, list(vertices), incident, adjacent


def geometry(deleted, path):
    normals, offsets, vertices, incident, adjacent = source(deleted)
    normal, offset = sample.cut_plane(vertices, adjacent, incident, path, normals, offsets, 1)
    assert {i for i,v in enumerate(vertices) if sample.dot(normal,v) > offset} == set(path)
    normals = normals + [normal]
    offsets = offsets + [offset]
    # A strict interior origin gives positive volumes in the pyramid decomposition.
    retained = [v for i,v in enumerate(vertices) if i not in path]
    inner = tuple(sum(row)/len(retained) for row in zip(*retained))
    offsets = [h-sample.dot(a,inner) for a,h in zip(normals,offsets)]
    assert min(offsets) > 0
    integral = [tuple(x*b.denominator for x in a) for a,b in zip(normals,offsets)]
    return proof_core.geom(range(13),integral,[h.numerator for h in offsets])


def check(i,deleted,path):
    body = geometry(deleted,path)
    normals, offsets, adjacent = body
    stable = []
    for j,(n,h) in enumerate(zip(normals,offsets)):
        margins = [offsets[k]*sample.dot(n,n)-h*sample.dot(n,normals[k]) for k in adjacent[j]]
        if min(margins) >= 0:
            assert min(margins) > 0
            stable.append(j)
    assert len(stable) == 2
    data = json.loads(lzma.decompress((HERE/'records'/f'{i:02}.xz').read_bytes()))
    assert data['ids'] == list(range(13))
    assert certify.verify(data,body) == set(range(13))
    print(f'{i:02} deleted {deleted}, path {path}, stable {stable}, all 13 roots excluded',flush=True)
    return len(data['roots'])


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    line, = [s for s in (SAMPLES/'REPLAY.txt').read_text().splitlines()
             if s.startswith('Bistable primary controls')]
    cases = ast.literal_eval(line.split(':',1)[1].strip())
    assert len(set(cases)) == len(cases) == 38
    count = sum(check(i,deleted,path) for i,(deleted,path) in enumerate(cases))
    print(f'{len(cases)} affine families, {count} excluded roots, minimum two on every family.')


if __name__ == '__main__':
    main()
