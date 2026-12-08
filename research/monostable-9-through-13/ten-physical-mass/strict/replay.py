"""Verify every reported rational positive and negative point test, plus robust boxes."""
from pathlib import Path
import sys,json
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D))
from boxes import F,rows,replay
from physical import exact_check
def point_tests():
    keys=set(json.loads((D/"boxes.json").read_text()))
    assert keys=={f.stem for f in D.glob("[0-9]*.json")}=={f.stem.split("-")[1] for f in D.glob("open-*.json")}
    for f in sorted(D.glob('open-*.json')):
        key=f.stem.split('-')[1];local=json.loads(f.read_text());proofs=json.loads((D/f'proof-{key}.json').read_text())
        closed=[]
        for source,w in proofs.items():
            labels=list(map(int,source.split(',')));assert len(set(labels))==len(labels) and all(0<=h<10 for h in labels)
            exact_check(key,labels,2,w)
            if len(labels)==1:closed+=labels
        for source,q in local.items():
            h=int(source);n,rs=rows(key,[h],2);a=list(map(F,q));assert len(a)==n
            assert all(sum(c*a[i] for i,c in r.items())>=t for r,t in rs)
        assert set(closed).isdisjoint(map(int,local)) and set(closed)|set(map(int,local))==set(range(10))
        print(key,'exactly obstructed individual sources',closed,'other individual sources exactly feasible')
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Run without -O.')
    point_tests();replay()
