"""Run one solver instance at a time; reuse existing exact root-alternative certificates."""
import subprocess,sys,os
from pathlib import Path
from moment_base import TREES
p=Path('../nine-grams/bary-parts')
ids=[193,198,199,204,205,206,207,252,253,254,255,256,257,258,278,279,280,281,282,283,284]
for name in sys.argv[1:]:
    for k in ids:
        js=[str(j)for j in range(9)if not any(p.glob(f'{k}-{j}-*.json')) and not any(Path('.').glob(f'dual-{k}-*-{j}.json.gz'))]
        if not js:continue
        print('TEST',k,name,js,flush=True)
        r=subprocess.run([sys.executable,'solve.py',str(k),name,*js],env={**os.environ,'NINE_TREE':str(k)})
        if r.returncode:print('FAILED',k,r.returncode,flush=True)
