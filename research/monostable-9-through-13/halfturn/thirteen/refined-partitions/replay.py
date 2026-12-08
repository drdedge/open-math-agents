"""Replay additional two-height moment bounds for parallel classes at arbitrary angles."""
import json
import subprocess
import sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
PRIOR = HERE.parent/'direction-partitions'
sys.path.insert(0,str(PRIOR))
from replay import bounds, partitions


def main(workers):
    if not __debug__ or workers < 1:
        raise ValueError('Enable assertions and choose a positive worker count.')
    all_masks = set(partitions(0,[]))
    prior = json.loads((PRIOR/'covers.json').read_text())
    extra = json.loads((HERE/'covers.json').read_text())
    table = ''.join(f'{lo} {hi}\n' for lo,hi in map(bounds,range(721)))
    known = {tuple(masks) for masks, depth in prior}
    assert len(known) == len(prior)
    new = {tuple(masks) for masks, depth in extra}
    assert len(new) == len(extra) and known.isdisjoint(new) and known|new <= all_masks
    with TemporaryDirectory() as tmp:
        exe = Path(tmp)/'groups'
        subprocess.run(['c++','-std=c++17','-O3','-ftrapv','-DFINE_HEIGHT_SLICES',
                        HERE.parent/'two-directions/verify.cpp','-o',exe],check=True)

        def check(record):
            masks, depth = record
            text = subprocess.check_output([exe,'--groups',str(depth),*map(str,masks)],
                                           text=True,input=table).strip()
            fields = text.split()
            assert fields[:2+len(masks)] == ['groups',*map(str,masks),'349000..481000']
            assert fields[fields.index('unresolved')+1] == '0' and int(fields[-1]) > 10**6
            return text

        with ThreadPoolExecutor(workers) as pool:
            for line in pool.map(check,extra):
                print(line,flush=True)
    for size, previous in [(3,46),(4,4)]:
        cases = {p for p in all_masks if len(p)==size}
        def count(covered):
            return sum(any(all(any(m&s==m for s in p) for m in fine) for fine in covered)
                       for p in cases)
        assert count(known) == previous
        print(f'{size} directions: {previous} previously covered; {count(known|new)} of {len(cases)} now covered.')


if __name__=='__main__':
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)
