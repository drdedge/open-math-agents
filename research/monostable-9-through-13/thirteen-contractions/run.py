"""Execute all frozen standard-library proof and control checks."""
from pathlib import Path
import sys,os,runpy
root=Path(__file__).resolve().parent
sys.path.insert(0,str(root));os.chdir(root)
if not __debug__:raise RuntimeError('Use Python without -O so assertions run.')
for name,args in [('intervals',[]),('affine_ball',['--radius','1/20']),('axial_sink',[]),('diagonal',[]),('controls',[]),('crosscheck',[])]:
    sys.argv=[name+'.py',*args]
    runpy.run_path(str(root/(name+'.py')),run_name='__main__')
