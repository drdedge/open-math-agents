from pathlib import Path
import os,sys,subprocess,json
for k,j in [(254,6),(252,7),(253,7),(254,7),(254,8)]:
    filename=f'dual-{k}-m01-{j}.json.gz'
    if Path(filename).exists():continue
    env={**os.environ,'NINE_TREE':str(k),'PYTHONPATH':'/tmp/lts-monostable-clarabel','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'}
    subprocess.run([sys.executable,'-B','margin_solve.py',str(k),'m01',str(j)],env=env,check=True)
    if Path(filename).exists():subprocess.run([sys.executable,'-B','dual_check.py',filename],env=env,check=True)
