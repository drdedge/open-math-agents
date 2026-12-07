"""Combine independently replayed nine-face certificates by canonical rooted tree."""
import ast
import gzip
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT/'nine-grams'))
from verify import canonical_shape, shapes

def replay(path, *args, capture=False):
    env=dict(os.environ)
    env.pop('PYTHONOPTIMIZE',None)
    env.pop('NINE_TREE',None)
    result=subprocess.run([sys.executable,'-B',str(ROOT/path),*args],cwd=ROOT,env=env,
                          stdout=subprocess.PIPE if capture else None,text=True,check=True)
    if capture:
        print(result.stdout,end='',flush=True)
        return result.stdout.splitlines()[-1]

def main():
    if not __debug__:
        raise RuntimeError('Exact certificate replay requires Python assertions.')
    replay('nine-grams/verify.py')
    with gzip.open(ROOT/'nine-grams/nine.json.gz','rt') as f:
        gram={canonical_shape(record['parents']) for record in json.load(f)}
    trees=json.loads((ROOT/'nine-moments/trees.json').read_text())
    assert all(len(t)==8 and all(type(p) is int and 0<=p<i for i,p in enumerate(t,1)) for t in trees)
    labels=[canonical_shape(t) for t in trees]
    assert len(labels)==len(set(labels))==286 and set(labels)==shapes(9)
    replay('nine-path-complete/verify.py')
    replay('nine-fork/replay.py')
    replay('nine-two-arm/verify145.py')
    assert trees[145]==[0,0,1,2,3,4,5,6]
    assert trees[284]==[0,1,2,3,4,5,6,6]
    chain=canonical_shape(list(range(8)))
    line=replay('nine-moments/replay.py',capture=True)
    headline='Completely excluded trees '
    assert line.startswith(headline)
    extra=ast.literal_eval(line[len(headline):])
    assert all(type(i) is int and 0<=i<286 for i in extra)
    covered=gram|{chain,labels[145],labels[284]}|{labels[i] for i in extra}
    line=replay('nine-weighted/analytic_caps.py',capture=True)
    assert line.startswith('Angular exclusions ')
    angular=ast.literal_eval(line.removeprefix('Angular exclusions '))
    assert 145 in angular and 205 in angular
    covered.update(labels[i] for i in angular)
    line=replay('nine-weighted/replay.py','255','256','257','258',capture=True)
    assert line=='Completely excluded trees [255, 256, 257, 258]'
    covered.update(labels[i] for i in (255,256,257,258))
    for i in (252,253):
        line=replay('nine-height6-a/replay.py',str(i),capture=True)
        assert line==f'Tree {i} exact supported minima {list(range(9))}'
        covered.add(labels[i])
    replay('nine-279/replay.py','--require-all')
    assert trees[279]==json.loads((ROOT/'nine-279/trees.json').read_text())[279]
    line=replay('nine-near-path/verify.py','283',capture=True)
    assert line==f'283 checked root support labels {list(range(9))}'
    assert trees[283]==[0,1,2,3,4,5,5,6]
    covered.update((labels[279],labels[283]))
    replay('nine-middle-forks/replay.py')
    middle=json.loads((ROOT/'nine-middle-forks/trees.json').read_text())
    assert all(middle[i]==trees[i] for i in (280,281))
    covered.update(labels[i] for i in (280,281))
    for i in (252,280,281,282):
        file,=(ROOT/'nine-capped-bary').glob(f'cert-{i}--1-*.json.gz')
        replay('nine-capped-bary/verify.py',str(file))
        covered.add(labels[i])
    replay('tree-254/replay254.py')
    assert trees[254]==[0,0,1,2,3,5,6,7]
    covered.add(labels[254])
    assert trees[278] == [0,0,1,3,4,5,6,7]
    replay('tree-278-seven/replay.py')
    replay('tree-278-six/replay.py')
    replay('tree-278-final/verify.py')
    covered.add(labels[278])
    remaining=[i for i,k in enumerate(labels) if k not in covered]
    assert remaining == []
    print(f'Covered {len(covered)} of 286 nine-face blocker trees.')
    print('Remaining tree indices',remaining)

if __name__=='__main__':
    main()
