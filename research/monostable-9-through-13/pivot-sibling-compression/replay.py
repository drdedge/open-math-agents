"""Certify pivot projections using Gram-preserving compression of sibling leaves."""
import importlib.util
from fractions import Fraction as F
from functools import cache
from pathlib import Path
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path.insert(0,str(ROOT))
from root_leaf_reduction import canonical

TWELVE=[1570,1580,1587,1609,1618,1626,1675,1682,1702,1720,1730]
THIRTEEN=TWELVE+[2966,3005,3015,3022,3365,3371,3531,3936,4010,4061,4071,4078,4221,4471,4483]


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


@cache
def compress(branch, depth=1):
    out=set()
    leaves=branch.count(())
    # The whole normal tree has maximum depth six. The pivot is at depth one.
    minimum=2 if depth+1<=3 else 3
    for copies in range(minimum,leaves):
        out.add(canonical([t for t in branch if t]+[()]*copies))
    for i,child in enumerate(branch):
        for changed in compress(child,depth+1):
            out.add(canonical([*branch[:i],changed,*branch[i+1:]]))
    return out


def verify_all():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    extension=load("root_leaf_pivot",ROOT/"thirteen-pivot-root-leaves/replay.py")
    base,old=extension.verified_templates()
    gram=base.load("twelve_gram_sibling",ROOT/"twelve-two-centroid/verify_cap.py")
    verified=sorted(base.conditional(path,gram) for path in HERE.glob("cut-*.json.gz"))
    assert verified==TWELVE
    # If mass >=20/27 belonged to a shallow sibling group, the root opposite
    # projection could not reach 1/3. All other labels have depth <=6.
    assert F(20,27)*F(1,4)+F(7,27)*F(49,100)<F(1,3)
    accepted=extension.pivot_templates(base,old+verified)
    for m in range(1,12):
        for tree in base.trees(m):
            if compress(tree)&accepted:
                accepted.add(tree)
    for i in THIRTEEN:
        tree=base.trees(13)[i]
        assert tree.count(())>=1 and sum(bool(c) for c in tree)==1
        p=1+tree.count(())
        assert base.geometry(base.parents(tree),p)=="terminal pair"
        assert tree[-1] in accepted
    print("twelve-face pivot exclusions",TWELVE)
    print("thirteen-face projection transfers",sorted(THIRTEEN))
    return {10:set(),11:set(),12:set(TWELVE),13:set(THIRTEEN)}


if __name__=="__main__":
    verify_all()
