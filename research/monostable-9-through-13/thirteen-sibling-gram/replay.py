"""Forty-three direct variance-preserving reductions to a single-root-column dual."""
import importlib.util
import json
import sys
from fractions import Fraction as F
from functools import cache
from pathlib import Path

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(ROOT),str(ROOT/"eleven-face"),str(ROOT/"nine-weighted")]
from verify import trees
from root_leaf_reduction import canonical,all_depths
from shape205 import cosine


@cache
def upper(depth):
    return cosine(F(180,depth+1))[1]**(depth+1)


def reductions(tree):
    greatest=max(upper(d) for d in all_depths(tree) if d)
    def visit(t,depth):
        group=upper(depth+1)
        two=(20*group+7*max(greatest,group))/27<F(1,3)
        k=2 if two else 3
        for keep in range(k,t.count(())):
            yield canonical([child for child in t if child]+[()]*keep)
        for i,child in enumerate(t):
            for reduced in visit(child,depth+1):
                yield canonical([*t[:i],reduced,*t[i+1:]])
    return visit(tree,0)


def parents(t):
    result=[]
    def add(node,index):
        for c in node:
            result.append(index)
            add(c,len(result))
    add(t,0)
    return result


def verify_all():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    spec=importlib.util.spec_from_file_location("root_column_models",ROOT/"ten-centroid/verify_cap.py")
    gram=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gram)
    table=json.loads((HERE/"reductions.json").read_text())
    models={k:gram.model_for_face_count(k) for k in (11,12)}
    checked=set()
    for key,(size,index) in table.items():
        tree=trees(13)[int(key)]
        dest=trees(size)[index]
        assert dest in reductions(tree)
        if (size,index) in checked:
            continue
        folder={11:"eleven-centroid",12:"twelve-centroid"}[size]
        proof=ROOT/folder/f"cert-{index}--1-0.json.gz"
        assert models[size].replay(proof)==parents(dest)
        checked.add((size,index))
    result=set(map(int,table))
    assert len(result)==43 and len(checked)==42
    print("thirteen-face sibling compression exclusions",sorted(result))
    return {10:set(),11:set(),12:set(),13:result}


if __name__=="__main__":
    verify_all()
