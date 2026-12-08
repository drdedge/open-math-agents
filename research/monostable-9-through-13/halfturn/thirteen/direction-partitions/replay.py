"""Certify strip parallelism restrictions on the six-orbit half-turn path."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
import json
import subprocess
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / 'rotational-rings'))
from strips_driver import bounds


def partitions(label, groups):
    if label == 6:
        yield tuple(sorted(groups))
        return
    for k in range(len(groups)):
        new = list(groups)
        new[k] |= 1 << label
        yield from partitions(label + 1, new)
    yield from partitions(label + 1, [*groups, 1 << label])


def main(workers):
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    candidates = set(partitions(0, []))
    assert Counter(map(len, candidates)) == {1: 1, 2: 31, 3: 90, 4: 65, 5: 15, 6: 1}
    records = json.loads((HERE / 'covers.json').read_text())
    certified = {tuple(masks) for masks, level in records}
    assert len(certified) == len(records) and certified <= candidates
    table = ''.join(f'{lo} {hi}\n' for lo, hi in map(bounds, range(721)))
    with TemporaryDirectory() as work:
        exe = Path(work) / 'strip-partitions'
        source = HERE.parent / 'two-directions' / 'verify.cpp'
        subprocess.run(['c++', '-O3', '-std=c++17', '-ftrapv', source, '-o', exe], check=True)

        def check(record):
            masks, level = record
            output = subprocess.check_output([exe, '--groups', str(level), *map(str, masks)],
                                             input=table, text=True).strip()
            fields = output.split()
            assert fields[:1 + len(masks)] == ['groups', *map(str, masks)]
            assert fields[1 + len(masks)] == '349000..481000'
            assert fields[fields.index('unresolved') + 1] == '0'
            assert int(fields[-1]) > 10**6
            return output

        with ThreadPoolExecutor(max_workers=workers) as pool:
            for line in pool.map(check, records):
                print(line, flush=True)
    # A class of required parallel normals may split into several groups
    # in the estimate, since its two-smallest-ratio inequality allows this.
    for k, expected in [(3, 46), (4, 4)]:
        applicable = {p for p in candidates if len(p) == k and any(
            all(any(m & s == m for s in p) for m in fine) for fine in certified)}
        assert len(applicable) == expected
        print(f'{k} distinct directions: {expected} of {sum(len(p)==k for p in candidates)} partitions excluded.')


if __name__ == '__main__':
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
