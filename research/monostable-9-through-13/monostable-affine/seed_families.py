"""Fully affine search on the 24 nine-plane realizations of surviving blocker trees."""
import argparse
import itertools
import json
import lzma
from pathlib import Path

from affine import det, geom
from certify import Search, verify

HERE=Path(__file__).resolve().parent
def models():
    d=HERE.parent/'nine-grams'
    return json.loads((d/'full_dimensional.json').read_text())+[json.loads((d/'three_dimensional.json').read_text())]

def balanced_geometry(m):
    points=m['points']
    # Uniformly rescale and apply the inverse of the best-conditioned volume basis.
    # Cofactors put all polar vertices in the same cube, without rounding.
    a,b,c=max(itertools.combinations(points,3),key=lambda t:abs(det(*t)))
    scale=det(a,b,c)
    assert scale
    sign=1 if scale>0 else -1
    ns=[tuple(sign*x for x in (det(p,b,c),det(a,p,c),det(a,b,p))) for p in points]
    return geom(range(9),ns,[abs(scale)]*9)

def run(i,m,generate):
    root=HERE/'seed-certificates';root.mkdir(exist_ok=True)
    path=root/f'{i:02}.xz'
    data=json.loads(lzma.decompress(path.read_bytes())) if path.exists() else dict(ids=list(range(9)),roots={},parents=m['parents'])
    assert data['parents']==m['parents'] and data['ids']==list(range(9))
    geo=balanced_geometry(m)
    if generate:
        search=Search(data['ids'],geo)
        for j in range(9):
            if str(j) in data['roots']:continue
            try:p=search.prove([],set(range(9))-{j})
            except RuntimeError as e:
                print('Undecided',i,j,str(e),flush=True)
                continue
            assert verify(dict(ids=data['ids'],roots={str(j):p}),geo)=={j}
            data['roots'][str(j)]=p
            temp=path.with_suffix('.tmp')
            temp.write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode(),preset=1))
            temp.replace(path)
    return len(verify(data,geo))

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--generate',action='store_true');ap.add_argument('indices',nargs='*',type=int);args=ap.parse_args()
    ms=models();assert len(ms)==24
    for i in args.indices or range(24):
        count=run(i,ms[i],args.generate)
        print('Model',i,'excluded roots',count,flush=True)
        if not args.generate:
            assert count==9, 'Incomplete affine family certificate'
