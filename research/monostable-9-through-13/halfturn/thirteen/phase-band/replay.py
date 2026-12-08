"""Verify the angular partition and all 15 transverse extrema choices."""
from concurrent.futures import ThreadPoolExecutor
import io
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from radii import MAX_DEPTH, SCALE, radii


def leaf_tables(lower, upper, node, bounds):
    result = radii(lower, upper, bounds, need_widths=node is None)
    if result is None:
        yield None
        return
    table,angles = result
    if node is None:
        yield table
        return
    axis,mid,left,right = node
    assert 1<=axis<=6
    low,high = angles[axis-1]
    assert low<mid<high
    yield from leaf_tables(lower,upper,left,{**bounds,axis:(low,mid)})
    yield from leaf_tables(lower,upper,right,{**bounds,axis:(mid,high)})


def verify_table(executable, upper, table):
    if table is None:
        return 0,0
    stream = io.StringIO()
    np.savetxt(stream,table,fmt='%i')
    run = subprocess.run([executable,str(upper)], input=stream.getvalue(),
                         text=True,capture_output=True,check=True)
    visits,closed = map(int,run.stdout.split())
    assert visits == 2*closed-15 and closed >= 15
    return visits,closed


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    partitions = json.loads((HERE/'partitions.json').read_text())
    jobs = int(sys.argv[1]) if len(sys.argv)==2 else 1
    assert jobs>0 and len(sys.argv)<=2
    previous = partitions[0][0]
    with TemporaryDirectory() as temp, ThreadPoolExecutor(max_workers=jobs) as workers:
        exe = Path(temp)/'widths'
        subprocess.run(['c++','-std=c++17','-O3','-ftrapv',str(HERE/'widths.cpp'),
                        '-o',str(exe)],check=True)
        for lower,upper,tree in partitions:
            assert lower==previous and 470000<=lower<upper<=481913
            tables = leaf_tables(lower,upper,tree,{})
            tasks = [workers.submit(verify_table,exe,upper,table) for table in tables]
            visits,closed = map(sum,zip(*(task.result() for task in tasks)))
            print(f'{lower}..{upper}: {len(tasks)} angular leaves, {visits} slope nodes, '
                  f'{closed} strict slope leaves',flush=True)
            previous=upper
    assert previous >= MAX_DEPTH*SCALE


if __name__=='__main__':
    main()
