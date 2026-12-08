"""Replay exact feasible one-column witnesses, including their target-tree retractions."""
from templates import parents, canonical, ancestors, model
import profile
import json
from pathlib import Path
def run():
    targets=json.loads(Path('targets.json').read_text())
    assignments=json.loads(Path('template-map.json').read_text())
    witnesses={}
    for fname in sorted(set(assignments.values())):
        par,W=json.loads(Path(fname).read_text());par=tuple(par)
        profile.shape=lambda _,par=par:model(par)
        assert profile.validate((1,)*len(par),W)
        witnesses[fname]=canonical(par)
    for k,name in assignments.items():
        source=canonical(tuple(targets[k]))
        subtree=witnesses[name]
        assert subtree in ancestors(source,11-len(parents(subtree)))
    print('Verified',len(witnesses),'exact primal templates for',len(assignments),'twelve-face cases.')
if __name__=='__main__':run()
