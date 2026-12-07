"""Run a fixed secondary support query, one possible minimizing face at a time."""
from pathlib import Path
import os,sys,json,subprocess
def sweep(idx,j,name):
    folder=Path('splits')/f'{idx}-{j}'
    i,c=json.loads((folder/'query.json').read_text())
    for k in range(9):
        if (folder/f'gram-{k}.json.gz').exists() or any(Path('.').glob(f'cond-{k}-{idx}-*-{j}.json.gz')):continue
        if any(Path('.').glob(f'cond-{k}-*candidate-{idx}-{name}-{j}.npz')):continue
        extra=[[i,c,k]]
        file='solve.py' if name.startswith('f')else 'matrix_solve.py' if name.startswith('a')else 'mixed_solve.py'
        out=subprocess.run([sys.executable,file,str(idx),name,str(j)],env={**os.environ,'NINE_TREE':str(idx),'NINE_EXTRA':json.dumps(extra)})
        if out.returncode:print('conditional solver exit',out.returncode,extra,flush=True)
if __name__=='__main__':sweep(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3])
