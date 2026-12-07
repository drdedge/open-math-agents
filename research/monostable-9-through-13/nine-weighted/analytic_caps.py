"""Classify rooted shapes by the 2/5 barycentric cap and angular envelopes."""
from fractions import Fraction
import json
from pathlib import Path
from shape205 import cosine,verify

def covered(parents,bound):
    depths=[0]
    for parent in parents:
        depths.append(depths[parent]+1)
    # Opposite projection at depth d is at most cos(pi/(d+1))^(d+1).
    supports=sorted((cosine(Fraction(180,d+1))[1]**(d+1) for d in depths[1:]),reverse=True)
    a,b,c=supports[:3]
    if (2*a+2*b+c)/5 < Fraction(1,3):
        return True
    return max(depths)==5 and depths.count(4)==depths.count(5)==1 and bound<Fraction(1,3)

if __name__=='__main__':
    trees=json.loads(Path(__file__).with_name('trees.json').read_text())
    bound=verify()
    print('Angular exclusions',[i for i,tree in enumerate(trees) if covered(tree,bound)])
