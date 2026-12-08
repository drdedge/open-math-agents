"""Optional exhaustive check of the six-label rule through thirteen faces."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path[:0]=[str(HERE),str(HERE.parent)]
from replay import verified_templates,pivot_templates,support_branches

if __name__=="__main__":
    base,ids=verified_templates()
    templates=pivot_templates(base,ids)
    eligible={}
    for n in range(1,12):
        for tree in base.trees(n):
            requirements=support_branches(base,tree)
            if requirements is not None:
                eligible[tree]=set(requirements)
    counts=[]
    while True:
        proven={s for s,requirements in eligible.items() if requirements<=templates}
        added=proven-templates
        counts.append(len(added))
        if not added:break
        templates.update(added)
    assert counts==[366,0]
    print("newly certified pivot branches by iteration",counts)
