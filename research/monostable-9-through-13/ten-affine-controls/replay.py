"""Replay the identity and best trial metrics and all affine exclusions without NumPy."""
import json,lzma
from pathlib import Path
from proof_core import balanced,dot,det,geom,verify
def stable(geometry,L):
    ns,hs,adj=geometry
    assert all(len(r)==3 and all(type(i) is int for i in r) for r in L) and det(*L)!=0
    N=[tuple(dot(v,k)for k in zip(*L))for v in ns]
    gaps=[max(dot(v,u)*h-dot(v,v)*k for j,(u,k) in enumerate(zip(N,hs)) if j!=i) for i,(v,h) in enumerate(zip(N,hs))]
    assert all(g!=0 for g in gaps)
    return [i for i,g in enumerate(gaps) if g<0]
def check_one(base,f,trial):
    p,A=json.loads(f.read_text());n=len(A);assert n==10
    balanced_geo=balanced(A);original=geom(range(n),A,[1]*n)
    r=trial[f.stem];st=stable(balanced_geo,r['metric_factor'])
    assert st==r['stable'] and len(st)==2
    I=[[int(i==j) for j in range(3)]for i in range(3)]
    assert stable(original,I)==r['identity_stable']
    cert=json.loads(lzma.decompress((base/'proofs'/(f.stem+'.xz')).read_bytes()))
    assert cert['ids']==list(range(n))
    assert verify(cert,balanced_geo)==set(range(n))
    print(f.stem,'minimum 2 among nondegenerate affine images; labels',st,flush=True)
def main():
    base=Path(__file__).parent
    trial={r['id']:r for r in json.loads((base/'trials.json').read_text())}
    assert len(trial)==9
    for f in sorted((base/'inputs').glob('*.json')):
        check_one(base,f,trial)
    assert set(trial)=={f.stem for f in (base/'inputs').glob('*.json')}
if __name__=='__main__':main()
