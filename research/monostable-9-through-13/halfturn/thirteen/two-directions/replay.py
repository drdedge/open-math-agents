"""Replay every nontrivial partition of six horizontal strip directions."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here.parents[2] / 'rotational-rings'))
from strips_driver import bounds

if not __debug__:
    raise RuntimeError('Enable assertions.')
table = ''.join(f'{a} {b}\n' for a,b in map(bounds,range(721)))
with TemporaryDirectory() as work:
    exe = Path(work)/'two-directions'
    subprocess.run(['c++','-O3','-std=c++17','-ftrapv',str(here/'verify.cpp'),'-o',str(exe)],check=True)
    total_nodes = total_leaves = 0
    margin = None
    for mask in range(1,32):
        output = subprocess.check_output([exe,str(mask)], input=table, text=True).strip()
        print(output,flush=True)
        words = output.split()
        assert int(words[words.index('unresolved')+1]) == 0
        total_nodes += int(words[words.index('nodes')+1])
        total_leaves += int(words[words.index('leaves')+1])
        bound = int(words[words.index('worst')+1])
        assert bound>1050000
        margin = bound if margin is None else min(margin,bound)
    print(f'31 partitions, {total_nodes} nodes, {total_leaves} leaves, minimum ratio bound {margin}/1000000')
