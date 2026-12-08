"""Replay both sides of the entire root-column classification, using only the standard library."""
from pathlib import Path
import json,os,runpy
from replay import run as replay_duals
from feasible import witness
from balance import balanced
def run():
    os.chdir(Path(__file__).resolve().parent)
    excluded={str(k) for k in replay_duals()}
    ts=json.loads(Path('targets.json').read_text())
    planar={k for k,p in ts.items() if witness(p) or balanced(p)}
    runpy.run_path('replay-templates.py',run_name='__main__')
    templates=set(json.loads(Path('template-map.json').read_text()))
    runpy.run_path('replay-direct.py',run_name='__main__')
    direct={p.name[9:].split('.')[0] for p in Path('.').glob('feasible-*.json.gz')}
    primal=planar|templates|direct
    assert not excluded & primal
    remaining=set(ts)-excluded-primal
    print(len(excluded),'exact exclusions;',len(primal),'exact feasible relaxations;',len(remaining),'unclassified.')
    assert not remaining and excluded|primal==set(ts)
if __name__=='__main__':run()
