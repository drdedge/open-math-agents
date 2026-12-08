"""Transfer the twelve-label root-pivot projection after compressing exterior root leaves."""
import importlib.util
from functools import cache
from itertools import combinations
import json
from fractions import Fraction as F
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent

def verified_templates():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    path=ROOT/"pivot-tail-families/replay.py"
    spec=importlib.util.spec_from_file_location("pivot_families",path)
    base=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    src=path.parent
    gram=base.load("cap12",ROOT/"twelve-two-centroid/verify_cap.py")
    expected=json.loads((src/"conditional-ids.json").read_text())
    cuts=sorted(base.conditional(receipt,gram) for receipt in src.glob("cut-*.json.gz"))
    assert cuts==expected and len(cuts)==29
    assert 1-F(1,3)/F(49,100)==F(47,147)<F(10,27)
    return base,cuts


def root_leaf_extensions(base,cuts):
    forest=base.trees(13)
    result=set()
    for i in cuts:
        old=base.trees(12)[i]
        assert old.count(())>=1 and sum(bool(c) for c in old)==1
        larger=((),*old)
        j=forest.index(larger)
        tree=base.parents(larger)
        bigpivot=1+larger.count(())
        assert base.geometry(tree,bigpivot)=="terminal pair"
        depths=[0]
        for x in tree:depths.append(1+depths[x])
        assert max(depths)==6
        result.add(j)
    assert sorted(result)==cuts
    print("thirteen-face exclusions by root-leaf compression",sorted(result))
    return {10:set(),11:set(),12:set(),13:result}


def pivot_templates(base,cuts):
    from root_leaf_reduction import leaf_deletions
    @cache
    def downward(t):
        return {t} | {u for child in leaf_deletions(t) for u in downward(child)}
    return {s for i in cuts for s in downward(base.trees(12)[i][-1])}


def support_branches(base, pivot_branch):
    from root_leaf_reduction import canonical
    t=base.parents(((),pivot_branch))
    depth=[0]
    for q in t:depth.append(depth[q]+1)
    if max(depth)>6:
        return None
    depth_bound=[0,0,125,250,347,422,490]
    shapes=[]
    for selected in combinations(range(1,len(t)+1),min(len(t),6)):
        bound=sorted((depth_bound[depth[k]] for k in selected),reverse=True)
        if len(bound)<3 or 10*bound[0]+10*bound[1]+7*bound[2]<9000:
            continue
        keep={0,2,*selected}
        for k in range(len(t),0,-1):
            if k in keep:keep.add(t[k-1])
        def branch(k):
            return canonical([branch(j) for j,q in enumerate(t,1) if q==k and j in keep])
        shapes.append(branch(2))
    return shapes


def six_label_supports(base,cuts):
    templates=pivot_templates(base,cuts)
    targets={12:[262],13:[109,213,252,262,269,531,635,674]}
    result={n:set() for n in range(10,14)}
    for n,indices in targets.items():
        for i in indices:
            shape=base.trees(n)[i]
            assert shape.count(())>=1 and sum(bool(c) for c in shape)==1
            pivot=1+shape.count(())
            assert base.geometry(base.parents(shape),pivot)=="terminal pair"
            branches=support_branches(base,shape[-1])
            assert branches is not None and all(b in templates for b in branches)
            print(n,"faces, six-label support transfer",i,"retained alternatives",len(branches))
            result[n].add(i)
    return result


def verify_all():
    import sys
    sys.path.insert(0,str(ROOT))
    base,cuts=verified_templates()
    extensions=root_leaf_extensions(base,cuts)
    sparse=six_label_supports(base,cuts)
    return {n:extensions[n]|sparse[n] for n in extensions}


if __name__=="__main__":
    verify_all()
