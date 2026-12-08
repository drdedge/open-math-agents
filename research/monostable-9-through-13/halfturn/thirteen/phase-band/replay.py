"""Verify the angular partitions and the slope cover at every terminal cell."""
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


def verify(executable, lower, upper, node, bounds):
    result = radii(lower, upper, bounds)
    if result is None:
        return 1,0,0
    table,angles = result
    if node is None:
        stream = io.StringIO()
        np.savetxt(stream,table,fmt='%i')
        run = subprocess.run([executable,str(upper)], input=stream.getvalue(),
                             text=True, capture_output=True, check=True)
        visits,closed = map(int,run.stdout.split())
        assert visits == 2*closed-15 and closed >= 15
        return 1,visits,closed
    axis,mid,left,right = node
    assert 1<=axis<=6
    low,high = angles[axis-1]
    assert low<mid<high
    first = verify(executable,lower,upper,left,{**bounds,axis:(low,mid)})
    second = verify(executable,lower,upper,right,{**bounds,axis:(mid,high)})
    return tuple(a+b for a,b in zip(first,second))


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    partitions = json.loads((HERE/'partitions.json').read_text())
    previous = partitions[0][0]
    with TemporaryDirectory() as temp:
        exe = Path(temp)/'widths'
        subprocess.run(['c++','-std=c++17','-O3','-ftrapv',str(HERE/'widths.cpp'),
                        '-o',str(exe)],check=True)
        for lower,upper,tree in partitions:
            assert lower==previous and 470000<=lower<upper<=481913
            counts = verify(exe,lower,upper,tree,{})
            print(f'{lower}..{upper}: {counts[0]} angular leaves, {counts[1]} slope nodes, '
                  f'{counts[2]} strict slope leaves',flush=True)
            previous=upper
    assert previous >= MAX_DEPTH*SCALE


if __name__=='__main__':
    main()
