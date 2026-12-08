"""Independently check coverage and cap geometry for completed seven-vertex pairs."""
import argparse
import ast
from collections import Counter
import json
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from run import RESEARCH, EXPECTED, path
sys.path.insert(0,str(RESEARCH/'thirteen-large-cuts-09-10'))
from cuts import verify_moments
from five_cone import dot, prep, sandwich
from all_patterns import patterns


def verify_pair(arg):
    ledger, reference=arg
    data=json.loads(ledger.read_text())
    pair=tuple(data['pair'])
    assert data['size']==7 and ledger.resolve()==path(pair,7)
    rows=data['rows']
    counts=Counter(row[2] for row in rows)
    assert len(rows)==reference[pair]
    assert (counts[1],len(rows))==EXPECTED[pair,7]
    ns,faces,adj,_,raw,vertices,_=prep(pair,1024,7)
    points,weight,moment=sandwich.base.geom(ns,[dot(n,n) for n in ns])
    masks=sorted(m for m in patterns(list(points),faces) if m.bit_count()==7)
    assert [r[0] for r in rows]==masks
    for mask,crossings,stage,nodes,cells in rows:
        group=tuple(i for i in range(20) if mask>>i&1)
        assert crossings==sum(j not in group for i in group for j in adj[i])
        generators=[r for r,(pos,neg) in raw.items() if not(pos & ~mask or neg & mask)]
        plane=tuple(map(sum,zip(*generators)))
        signs=[dot(plane,v) for v in vertices]
        assert all(signs) and all((g>0)==bool(mask>>i&1) for i,g in enumerate(signs))
        verify_moments(points,faces,adj,group,signs,weight,moment)
    assert not data['unresolved_samples'] and not counts[0]
    return pair, len(rows), counts


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('ledgers', nargs='*',type=Path)
    args = parser.parse_args()
    reference = {}
    for line in (RESEARCH/'thirteen-four-vertex-cuts/ALL-PATTERNS.txt').read_text().splitlines():
        match = re.fullmatch(r'(\(\d+, \d+\)) (\[.*\])',line)
        if match:
            pair,counts=map(ast.literal_eval,match.groups())
            reference[pair]=dict(counts).get(7,0)
    assert len(reference)==91
    manifest=json.loads((HERE/'manifest.json').read_text())
    fixed=[tuple(p) for p in manifest['pairs']]
    assert fixed==sorted(set(fixed)) and len(fixed)<=91
    assert {path(p,7) for p in fixed}==set((HERE/'ledgers/size-7').glob('*.json'))
    ledgers=args.ledgers or [path(p,7) for p in fixed]
    totals=Counter()
    overlap=0
    prior={tuple(p) for p in manifest['prior_pairs']}
    assert len(prior)==45 and prior<=set(fixed)
    initial=Counter()
    from concurrent.futures import ProcessPoolExecutor
    with ProcessPoolExecutor(max_workers=2) as pool:
        for pair,n,counts in pool.map(verify_pair,[(p,reference) for p in sorted(ledgers)]):
            totals.update(counts)
            overlap+=n if pair in prior else counts[1]
            if pair in prior:initial.update(counts)
            print(pair,n,[counts[k] for k in range(5)],'cap and retained moments agree',flush=True)

    if not args.ledgers:
        assert [initial[k] for k in range(5)]==[0,1082,3002,14,24]
        assert [totals[k] for k in range(5)]==manifest['stages']
        n=sum(totals.values())
        assert n==manifest['masks']
        assert overlap==manifest['overlap_with_prior']
        assert n-overlap==manifest['additional_to_prior']
        ten=json.loads((RESEARCH/'thirteen-ten-cut-00-02/ledger.json').read_text())
        assert all(r[0].bit_count()==10 for r in ten)
        ten_additions=sum(r[2]==2 for r in ten)
        previous=38006+sum(initial.values())-initial[1]-72+ten_additions
        assert ten_additions==23 and previous==manifest['prior_fixed_total']==40997
        assert previous+n-overlap==manifest['total']
        print(f'{n} certified across {len(fixed)} controls, {overlap} overlap with {previous}, {n-overlap} additional, total {previous+n-overlap}.')


if __name__=='__main__':
    main()
