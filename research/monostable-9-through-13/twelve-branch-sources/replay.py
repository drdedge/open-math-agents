"""Replay the ordinary capped-source obstructions for the selected branch families."""
import gzip
import json
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "twelve-two-centroid"))
from classify_full import forest, parents
from verify_cap import replay


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    shapes = forest(11, 1)
    assert len(shapes) == 4766
    receipts = sorted(HERE.glob("cert-*.json.gz"))
    selected = json.loads((HERE / "sources.json").read_text())
    checked = set()
    for path in receipts:
        index = int(path.name.split("-")[1])
        proof = json.loads(gzip.decompress(path.read_bytes()))
        assert proof["parents"] == parents(shapes[index])
        assert proof["labels"] == selected[str(index)]
        assert index not in checked
        checked.add(index)
        replay(path)
    assert checked == set(map(int, selected))
    print("additional twelve-face whole-tree exclusions", sorted(checked))


if __name__ == "__main__":
    main()
