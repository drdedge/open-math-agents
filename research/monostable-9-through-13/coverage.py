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

def replay(path, *, capture=False):
    env=dict(os.environ)
    env.pop('PYTHONOPTIMIZE',None)
    env.pop('NINE_TREE',None)
    result=subprocess.run([sys.executable,'-B',str(ROOT/path)],cwd=ROOT,env=env,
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
    remaining=[i for i,k in enumerate(labels) if k not in covered]
    print(f'Covered {len(covered)} of 286 nine-face blocker trees.')
    print('Remaining tree indices',remaining)

if __name__=='__main__':
    main()
