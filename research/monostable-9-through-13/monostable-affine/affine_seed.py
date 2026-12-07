"""Search all affine images of a supplied bounded polar point configuration."""
import json
from pathlib import Path
from affine import geom, dot
from certify import Search, verify

def main():
    here=Path(__file__).resolve().parent
    ns=json.loads((here.parent/'nine-grams/three_dimensional.json').read_text())['points']
    ids=list(range(len(ns)))
    geometry=geom(ids,ns,[max(abs(v) for n in ns for v in n)]*len(ns))
    normals,heights,adj=geometry
    stable=[]
    for i,n in enumerate(ns):
        margins=[heights[j]*dot(n,n)-heights[i]*dot(n,m) for j,m in enumerate(ns) if j!=i]
        assert min(margins)!=0
        if min(margins)>0:stable.append(i)
    print('Stable faces at the homogeneous centroid:',stable,flush=True)
    target=here/'nine-seed-affine.json'
    data=json.loads(target.read_text()) if target.exists() else dict(ids=ids,roots={})
    search=Search(ids,geometry)
    for root in ids:
        if str(root) in data['roots']:continue
        try:p=search.prove([],set(ids)-{root})
        except RuntimeError as e:print(root,e,flush=True);continue
        assert root in verify(dict(ids=ids,roots={str(root):p}),geometry)
        data['roots'][str(root)]=p
        target.write_text(json.dumps(data,separators=(',',':')))
        print('Excluded root',root,flush=True)
    print('Certified affine roots',sorted(verify(data,geometry)),flush=True)
if __name__=='__main__':main()
