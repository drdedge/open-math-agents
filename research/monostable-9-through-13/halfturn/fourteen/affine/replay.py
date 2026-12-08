"""Verify the full affine minima of deletions 8 and 9 of the rational 14-face control."""
import json
import lzma
import sys
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'ten-affine-controls'))
from proof_core import balanced, dot, geom, verify

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    data = json.loads((HERE.parent / "planes.json").read_text())
    source = data["normals"]
    assert len(source) == 14
    for drop in (8, 9):
        A = source[:drop]+source[drop+1:]
        proof = json.loads(lzma.decompress((HERE / f"affine-{drop}.xz").read_bytes()))
        assert proof["ids"] == list(range(13))
        assert verify(proof, balanced(A)) == set(range(13))
        normals,supports,_ = geom(range(13), A, [data["denominator"]]*13)
        factors = [1,16,8]
        polar = [tuple(Fraction(x*f,h) for x,f in zip(n,factors)) for n,h in zip(normals,supports)]
        gaps = [max(dot(v,w)-dot(v,v) for j,w in enumerate(polar) if i!=j) for i,v in enumerate(polar)]
        assert all(gaps) and [i for i,g in enumerate(gaps) if g<0]==[0,12]
        print(f"Deletion {drop}: all 13 affine root labels excluded, minimum two attained at [0, 12].",flush=True)

if __name__ == "__main__":
    main()
