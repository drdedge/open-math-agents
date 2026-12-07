"""Replay strict-blocker certificates for affine images of Reshetov single-plane deletions."""
import json
import lzma
from pathlib import Path
from certify import verify

def main():
    source=Path(__file__).with_name('single-deletions.json.xz')
    records=json.loads(lzma.decompress(source.read_bytes()))
    assert len(records)==14
    total=0
    for dropped,data in enumerate(records):
        assert data['ids']==[i for i in range(14) if i!=dropped]
        assert verify(data)==set(range(13))
        total+=len(data['roots'])
        print(f'Deletion {dropped}: every stable root excluded',flush=True)
    print(f'Checked all {total} possible stable roots across 14 families.')

if __name__=='__main__':
    main()
