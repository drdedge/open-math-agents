"""Check the saved integer duals in the working tree-718 prefix model."""
import gzip
import json
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Enable assertions for certificate replay.")

directory = Path(__file__).resolve().parent
probe = runpy.run_path(str(directory / "probe.py"))
for minimum in (6, 7):
    for second in range(4):
        path = directory / f"cert-{minimum}{second}.json.gz"
        dual = json.loads(gzip.decompress(path.read_bytes()))
        assert probe["f"].certify(probe["model"](minimum, second), dual)
        print(f"Checked prefix {minimum}{second}")
