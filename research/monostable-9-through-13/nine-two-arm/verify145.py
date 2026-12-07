"""Replay the geometric and facet moment certificates for the complete tree."""
from pathlib import Path
import gzip
import json
from phase_check import extrema
from dual_check import verify

def main():
    base=Path(__file__).resolve().parent
    gaps=json.loads((base/'cross-gaps.json').read_text())
    assert extrema()==gaps
    assert len(gaps)==26
    print('verified all 26 cross-arm comparisons',flush=True)
    for name in ('m0_g','m013_g'):
        proof=json.loads(gzip.decompress((base/f'local-dual-{name}-7.json.gz').read_bytes()))
        assert proof['j']==7 and proof['name']==name
        verify(proof)
if __name__=='__main__':main()
