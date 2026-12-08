"""Conditional projection and structural ordinary-vector exclusions at 10–13 labels."""
import gzip
import importlib.util
import json
import sys
from fractions import Fraction as F
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / "eleven-face"), str(ROOT / "nine-weighted")]
from verify import trees
from shape205 import cosine


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def parents(t):
    result = []
    def visit(node, p):
        for child in node:
            result.append(p)
            visit(child,len(result))
    visit(t,0)
    return result


def geometry(tree, p):
    # Every nonroot label outside the pivot subtree must be a leaf at the root.
    d = {p:0}
    first = {}
    for i, q in enumerate(tree,1):
        if q in d:
            d[i] = 1+d[q]
            first[i] = i if q==p else first[q]
    if tree[p-1] != 0 or any(tree[i-1] or i in tree for i in range(1,len(tree)+1) if i not in d):
        return None
    deep = [i for i in d if d[i]>=4]
    if max(d.values())<=4:
        if len(deep)<=2:
            return "two depth-four labels"
        if len({first[i] for i in deep})==1:
            return "one first edge"
    if len(deep)==2 and {d[i] for i in deep}=={4,5}:
        # The depth-five vertex's parent is necessarily the unique depth-four vertex.
        return "terminal pair"
    return None


def conditional(path, gram):
    z = json.loads(gzip.decompress(path.read_bytes()))
    _, k, p, code = path.name.split(".")[0].split("-")
    k,p = int(k),int(p)
    labels = list(map(int,code.split("_")))
    tree = parents(trees(12)[k])
    assert z["parents"]==tree and z["p"]==p and z["labels"]==labels and z["omit"] is True
    assert geometry(tree,p)=="terminal pair"
    blocks, eq = gram.equalities(labels)
    fs = gram.forms(tree,-1)
    extra = [0]*gram.D
    extra[gram.col(0,0)],extra[gram.col(0,p)] = 96,-100
    fs.append(extra)
    assert len(z["weights"])==blocks and len(z["equal"])==len(eq)
    matrices = []
    for weights in z["weights"]:
        assert len(weights)==len(fs) and all(type(w) is int and w>=0 for w in weights)
        matrices.append([-2*sum(w*row[j] for w,row in zip(weights,fs)) for j in range(gram.D)])
    for multiplier, row in zip(z["equal"],eq):
        assert type(multiplier) is int
        for j,c in row.items():
            b,coord = divmod(j,gram.D)
            a,h = gram.pairs[coord]
            matrices[b][coord] -= multiplier*c*(1+(a==h))
    assert all(gram.definite(m) for m in matrices)
    print("conditional projection", k, "pivot", p, "PD blocks", blocks)
    return k


def verify_all():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    prior = load("prior_pivot_tail", ROOT / "eleven-pivot-tail/replay.py")
    assert prior.tail()<F(1,3)
    sec = 1/cosine(F(6))[0]
    assert sec*cosine(F(174,4))[1]**4<F(283,1000)
    assert sec*cosine(F(186,5))[1]**5<F(1,3)
    assert F(11,100)<F(1,3)
    assert (20*F(347,1000)+7*F(1,4))/27<F(1,3)
    found = {n:{i for i,t in enumerate(trees(n)) if len(t)==1 and geometry(parents(t),1)}
             for n in range(10,14)}
    print("structural whole-tree totals", {n:len(s) for n,s in found.items()})
    gram = load("twelve_capped_model", ROOT / "twelve-two-centroid/verify_cap.py")
    expected = list(map(int,json.loads((HERE/"conditional-ids.json").read_text())))
    verified = [conditional(path,gram) for path in sorted(HERE.glob("cut-*.json.gz"))]
    assert sorted(verified)==expected and not (set(verified)&found[12])
    found[12].update(verified)
    return found


def checkpoint_comparison(found):
    open_ids = {int(k):set(v) for k,v in json.loads(
        (ROOT/"pre-multiple-source-frontier.json").read_text()).items()}
    for n,name in [(11,"eleven-multiple-sources"),(12,"twelve-multiple-sources"),
                   (12,"twelve-branch-sources")]:
        for path in (ROOT/name).glob("cert-*.json.gz"):
            open_ids[n].discard(int(path.name.split("-")[1]))
    open_ids[11].difference_update({593,1716})
    assert {n:len(v) for n,v in open_ids.items()}=={10:46,11:286,12:1580,13:6751}
    expected = json.loads((HERE/"new-since-8ba99c6.json").read_text())
    new = {str(n):sorted(ids & open_ids[n]) for n,ids in found.items()}
    assert new == expected
    print("new direct exclusions relative to 8ba99c6", {n:len(k) for n,k in new.items()})


if __name__=="__main__":
    result = verify_all()
    checkpoint_comparison(result)
    for n in sorted(result):
        print(n, "whole-tree exclusions", len(result[n]))
