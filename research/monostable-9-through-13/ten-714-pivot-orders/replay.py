"""Exact capped-source order disjunction for pivot 4 on ten-face tree 714."""
import gzip
import json
import sys
from fractions import Fraction as F
from itertools import permutations
from math import lcm
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/"ten-all-source"), str(ROOT/"eleven-face")]
from verify import trees
import verify_cap as gram

LABELS = [0,1,4]
ORDERS = list(permutations((0,1,2,-1)))


def read(path):
    return json.loads(gzip.decompress(path.read_bytes()))


def packed(co):
    scale = lcm(*(x.denominator for x in co.values()))
    a = [0]*gram.D
    for (i,j),v in co.items():
        a[gram.col(i,j)] += int(v*scale)*(1+(i==j))
    return a


def rows(seq):
    p=4
    score={i:{(p,i):F(-1)} for i in (0,1,2)}
    score[-1]={(p,p):F(1,4)}
    top=seq[:seq.index(-1)]
    weighted={(p,p):F(-9)}
    for i,w in zip((top+(-1,)*3)[:3],(10,10,7)):
        for key,v in score[i].items():
            weighted[key]=weighted.get(key,0)+w*v
    out=[packed(weighted)]
    for a,b in zip(seq,seq[1:]):
        co=score[a].copy()
        for key,v in score[b].items():
            co[key]=co.get(key,0)-v
        out.append(packed(co))
    return out


def dual(z,tree,seq,root=-1):
    assert z["parents"]==tree and z["labels"]==LABELS and z["omit"] is True
    assert z["p"]==4 and z["sequence"]==list(seq)
    fs=gram.forms(tree,root)+rows(seq)
    count,equations=gram.equalities(LABELS)
    assert len(z["weights"])==count and len(z["equal"])==len(equations)
    matrices=[]
    for w in z["weights"]:
        assert len(w)==len(fs) and all(type(v) is int and v>=0 for v in w)
        matrices.append([-2*sum(v*f[i] for v,f in zip(w,fs)) for i in range(gram.D)])
    for v,eq in zip(z["equal"],equations):
        assert type(v) is int
        for idx,c in eq.items():
            b,i=divmod(idx,gram.D)
            a,h=gram.pairs[i]
            matrices[b][i]-=v*c*(1+(a==h))
    assert all(gram.definite(a) for a in matrices)


def primal(z,tree,seq):
    X=z["X"]
    assert z["labels"]==LABELS and len(z["weights"])==3
    fs=gram.forms(tree,-1)+rows(seq)
    def check(m):
        assert len(m)==gram.D and all(type(v) is int for v in m)
        assert gram.definite(m)
        val=[v*(1+(a!=b)) for v,(a,b) in zip(m,gram.pairs)]
        assert all(sum(c*v for c,v in zip(f,val))>=0 for f in fs)
    check(X)
    for h,ws in zip(LABELS,z["weights"]):
        ks=[k for k in range(10) if k!=h]
        assert len(ws)==9 and list(map(sum,zip(*ws)))==X
        for a in range(10):
            assert X[gram.col(a,h)]+3*sum(w[gram.col(a,k)] for w,k in zip(ws,ks))==0
        for w in ws:
            check(w)
            check([10*x-27*z for x,z in zip(X,w)])


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    tree=[]
    def visit(t,index):
        for child in t:
            tree.append(index)
            visit(child,len(tree))
    visit(trees(10)[714],0)
    assert tree==[0,1,2,3,4,5,6,5,8]
    counts=[0,0,0]
    for i,seq in enumerate(ORDERS):
        if seq[0]==-1:
            assert F(1,4)<F(1,3)
            counts[0]+=1
        elif i in (1,4,7):
            primal(read(HERE/f"primal-order-714-{i}.gz"),tree,seq)
            counts[1]+=1
            print("strict rational lifted primal",i,seq)
        else:
            dual(read(HERE/f"order-714-{i}.gz"),tree,seq)
            counts[2]+=1
    depth=[0]
    for par in tree:
        depth.append(depth[par]+1)
    swap=[0,1,2,3,4,5,8,9,6,7]
    assert all(swap[par]==tree[swap[i]-1] for i,par in enumerate(tree,1))
    assert {min(i,swap[i]) for i,d in enumerate(depth) if d>=4}=={4,5,6,7}
    for j in (4,5,6,7):
        dual(read(HERE/f"rootorder-714-7-{j}.gz"),tree,ORDERS[7],j)
    print("order 7 excluded for all physical root minimizers; orders 1 and 4 remain")
    assert F(3,33) + (1-F(1,33))/4 == F(1,3)
    assert counts==[6,3,15]
    print("twenty-four orders: six elementary exclusions, fifteen integer duals, three lifted primals")


if __name__=="__main__":
    main()
