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
    fixed = [(0,i) for i in range(1,7)] + [(9,10)]
    ledgers = args.ledgers or [path(p,7) for p in fixed]
    totals = Counter()
    overlap = 0
    for ledger in sorted(ledgers):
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
        totals.update(counts)
        overlap += counts[1] if pair!=(9,10) else len(rows)
        print(pair,len(rows),[counts[k] for k in range(5)],'cap and retained moments agree',flush=True)

    if not args.ledgers:
        assert [totals[k] for k in range(5)] == [0,204,413,3,10]
        assert sum(totals.values()) == 630 and overlap == 276
        print('630 certified, 276 already covered, 354 additional, total 38360.')


if __name__=='__main__':
    main()
