"""Facet consequences of the angular enclosure phase_check.py."""
from moment_base import ix,sum_forms as add,dot,vector
import json
from pathlib import Path
def gram_cuts(exposed=True):
    from rules import probes_for
    out=[];Q=10**8
    for pair,(gap,gram) in json.loads(Path(__file__).with_name('cross-gaps.json').read_text()).items():
        i,j=map(int,pair.split(','))
        out.extend((add((Q,{ix(i,i):1}),(-Q,{ix(i,j):1}),(-gap,{0:1})),
                    add((gram,{0:1}),(-Q,{ix(i,j):1}))))
    if not exposed:return out
    for ray,p in probes_for(7,True):
        for k in range(9):
            if k!=p:out.append(dot(ray,add((1,vector(p)),(-1,vector(k)))))
    return out
def extras(keys):
    from ranges import scalar_rows
    edges=[(i,p) for i,p in enumerate((0,0,1,2,3,4,5,6),1)]+[(7,8)]
    edges=edges+[(b,a)for a,b in edges]
    out=scalar_rows(keys,edges)
    K={k:i for i,k in enumerate(keys)}
    if (7,0,1) in K and (8,0,1) in K:
        for k in (7,8):
            # μ_k≥.27 for S_{k0}/3 in any representation of -a0/3.
            out.append({K[k,0,1]:100,0:-81})
    return out
