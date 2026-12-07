import os,sys,subprocess,time
from pathlib import Path
from moment_base import TREES
from orbit import orbit_key
def step(k,name):
    if k in (145,284,285):return
    org=Path('gram-parts')
    tr=TREES[k];done=set()
    for j in range(9):
        if (org/f'{k}-{j}.json.gz').exists() or any(Path('.').glob(f'dual-{k}-*-{j}.json.gz')):
            done.add(orbit_key(tr,j))
    need=[];touched=set()
    for j in sorted(range(9),reverse=True):
        key=orbit_key(tr,j)
        if key in done or key in touched:continue
        touched.add(key)
        if any(Path('.').glob(f'*candidate-{k}-{name}-{j}.npz')):continue
        need.append(str(j))
    if not need:return
    solver='mixed_solve.py' if name[0]=='m' else 'matrix_solve.py' if name[0]=='a' else 'solve.py'
    print('TEST',k,name,need,flush=True)
    cmd=[sys.executable,solver,str(k),name,*need]
    r=subprocess.run(cmd,env={**os.environ,'NINE_TREE':str(k)})
    if r.returncode:print('FAILED',k,r.returncode,flush=True)
if __name__=='__main__':
    while Path('/proc/'+sys.argv[1]).exists():time.sleep(1)
    for k in (205,207):step(k,'a01')
    for k in (205,207):step(k,'m012')
    rest=[252,253,254,255,256,257,258,278,279,280,281,282,283,284]
    for k in rest:step(k,'f0')
    for k in rest:step(k,'a01')
