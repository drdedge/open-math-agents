"""Check the capped planar source at each facet of exact ten-face controls."""
from fractions import Fraction as F
from pathlib import Path
import json
import runpy

HERE = Path(__file__).resolve().parent
module = runpy.run_path(str(HERE/'replay.py'))
geometry, dot = module['geometry'], module['dot']


def check(A,H,centers,edges):
    sources = 0
    positive_atoms = 0
    for i, a in enumerate(A):
        adjacent = {j:(weight,midpoint) for pair,(weight,midpoint) in edges.items()
                    if i in pair for j in pair if j!=i}
        mean = {k:1-dot(A[k],centers[i]) for k in range(len(A)) if k!=i}
        polar = {}
        for k,slack in mean.items():
            scale = dot(A[k],a)/dot(a,a)
            polar[k] = tuple((v-scale*u)/slack for u,v in zip(a,A[k]))
        tau = {j:weight*mean[j]/(2*H[i]) for j,(weight,_) in adjacent.items()}
        assert sum(tau.values())==1 and all(0<w<=F(1,3) for w in tau.values())
        assert all(sum(w*polar[j][k] for j,w in tau.items())==0 for k in range(3))
        for k,slack in mean.items():
            atoms = {j:tau[j]*(1-dot(A[k],midpoint))/slack
                     for j,(_,midpoint) in adjacent.items()}
            assert sum(atoms.values())==1 and atoms.get(k,0)==0
            assert all(0<=w<4 and (4-w)**2>=12 for w in atoms.values())
            for axis,target in enumerate(polar[k]):
                assert 2*sum(w*polar[j][axis] for j,w in atoms.items()) == -target
            sources += 1
            positive_atoms += sum(w>0 for w in atoms.values())
    return sources, positive_atoms


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    total_sources = total_atoms = 0
    root = HERE.parent
    for folder,indices in [(root/'ten-affine-controls/inputs',[324,341,707,712,713,715,716,717,718]),
                           (root/'ten-affine-seven/inputs',[545,546,547]),
                           (root/'ten-conditioned/controls',[545,546,547])]:
        for idx in indices:
            _,raw = json.loads((folder/f'{idx}.json').read_text())
            sources, atoms = check(*geometry(raw))
            total_sources += sources
            total_atoms += atoms
    print('Verified',total_sources,'facet-local planar source representations and',
          total_atoms,'positive edge weights on 15 exact controls.')
