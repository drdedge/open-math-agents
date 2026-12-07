import argparse,sys,os,json
from pathlib import Path
import numpy as np
from cuts import separate
ap=argparse.ArgumentParser();ap.add_argument('modeldir',type=Path);ap.add_argument('point',type=Path);ap.add_argument('--save',type=Path);a=ap.parse_args()
a.modeldir=a.modeldir.resolve()
sys.path.insert(0,str(a.modeldir))
point=a.point;parts=point.stem.split('-');i=int(parts[-3]); name=parts[-2];j=int(parts[-1])
os.environ['NINE_TREE']=str(i)
from basis import model
keys=model(j,name)[0]
x=np.load(point)['xs']
labs=[l for l in range(9) if any((k,0,l+1) in keys for k in range(9))]
scores=separate(keys,x,labs)
print('Selected labels',labs,'worst residual',scores[0],flush=True)
if a.save:a.save.write_text(json.dumps([s for v,s in scores if v<0][:16],indent=1))
from moment_base import rows,TREES
from cuts import complete_screen
fs=rows(TREES[i],[[0,j]],ordered=True,minimize=True)
scores=complete_screen(keys,x,labs,fs)
print('Full cone tests worst residual',scores[0],flush=True)
if a.save:a.save.write_text(json.dumps([s for v,s in scores if v < -1e-10][:32],indent=1))
