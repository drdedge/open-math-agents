"""Recompute all new three-strip certificates and their orientation neighborhoods."""
import json
import sys
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from pathlib import Path
from subprocess import check_call, check_output
from tempfile import TemporaryDirectory

here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parent / "direction-partitions"))
from replay import bounds, partitions

def main(workers):
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    candidates = {p for p in partitions(0, []) if len(p) == 3}
    known = json.loads((here.parent / "direction-partitions/covers.json").read_text())
    baseline = {p for p in candidates if any(
        all(any(m & s == m for s in p) for m in masks) for masks, _ in known
    )}
    assert len(candidates) == 90 and len(baseline) == 46
    records = json.loads((here / "covers.json").read_text())
    new = {tuple(masks) for masks, _, _ in records}
    assert len(new) == len(records) and new <= candidates - baseline
    table = "".join(f"{lo} {hi}\n" for lo, hi in map(bounds, range(721)))
    with TemporaryDirectory() as temp:
        executables = {}
        for slabs in {record[2] for record in records}:
            assert slabs in (32, 64)
            exe = Path(temp) / f"three-strip-{slabs}"
            check_call(["c++", "-std=c++17", "-O3", "-ftrapv", f"-DHEIGHT_SLABS={slabs}",
                        here / "verify.cpp", "-o", exe])
            executables[slabs] = exe
        def check(record):
            masks, depth, slabs = record
            exe = executables[slabs]
            line = check_output([exe, str(depth), *map(str, masks)], text=True, input=table).strip()
            fields = line.split()
            assert fields[:5] == ["groups", *map(str, masks), "349000..481000"]
            assert fields[-4:-1] == ["unresolved", "0", "worst"]
            ratio = Fraction(int(fields[-1]), 10**6)
            assert ratio > 1
            return f"{line} slabs {slabs}", ratio
        with ThreadPoolExecutor(max_workers=workers) as pool:
            worst = min(emit(line, ratio) for line, ratio in pool.map(check, records))
    r = Fraction(9999999, 10000000)
    assert r*r*worst > 1
    print(f"Baseline {len(baseline)}; additional {len(new)}; combined {len(baseline | new)}/90.")
    print(f"Minimum certified ratio {worst}; common determinant threshold {r}.")

def emit(line, ratio):
    print(line, flush=True)
    return ratio

if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
