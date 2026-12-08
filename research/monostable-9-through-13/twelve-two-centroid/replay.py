"""Replay two-source exclusions on survivors of the complete root-only classification."""
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'ten-centroid'))
from verify_cap import model_for_face_count

def replay():
    if not __debug__:
        raise RuntimeError('Enable assertions for certificate replay.')
    first = HERE.parent / 'twelve-centroid'
    targets = json.loads((first / 'targets.json').read_text())
    root_exclusions = {f.name.split('-')[1] for f in first.glob('cert-*--1-0.json.gz')}
    result = {}
    model = model_for_face_count(12)
    for proof in sorted(HERE.glob('cert-*.json.gz')):
        index = proof.name.split('-')[1]
        data = json.loads(gzip.decompress(proof.read_bytes()))
        assert len(data['labels']) == 2 and data['labels'][0] == 0
        assert index in targets and index not in root_exclusions
        assert targets[index] == model.replay(proof)
        result[index] = targets[index]
    return result

if __name__ == '__main__':
    rows = replay()
    print(f'{len(rows)} distinct two-source exclusions among twelve-face root-model survivors.')
