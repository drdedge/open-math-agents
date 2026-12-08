"""Replay the whole-tree and two conditional angular-source certificates exactly."""
from pathlib import Path
import gzip
import json
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
sys.path[:0]=[str(HERE),str(ROOT/'eleven-source-witnesses'),str(ROOT/'eleven-face')]
from verify import trees
from verify_cap import D,forms,pairs,definite
from geometry import geometry
from mass_bounds import build

def parents(tree):
    result=[]
    def visit(node,index):
        for child in node:
            result.append(index)
            visit(child,len(result))
    visit(tree,0)
    return result

def verify(path,index,root,labels):
    data=json.loads(gzip.decompress(path.read_bytes()))
    tree=parents(trees(11)[index])
    assert data['parents']==tree
    assert data['labels']==labels and data['omit'] is True
    assert labels[0]==0 and len(set(labels))==len(labels) and all(0<=h<11 for h in labels)
    if root>=0:
        assert data['root']==root and data['index']==str(index)
    rows=forms(tree,root)+geometry(tree)
    blocks,equalities=build(tree,labels[1:])
    assert len(data['weights'])==len(blocks)+1 and len(data['equal'])==len(equalities)
    matrices=[]
    for weights in data['weights']:
        assert len(weights)==len(rows) and all(type(w) is int and w>=0 for w in weights)
        matrices.append([-2*sum(w*row[t] for w,row in zip(weights,rows)) for t in range(D)])
    for multiplier,equality in zip(data['equal'],equalities):
        assert type(multiplier) is int
        for entry,value in equality.items():
            block,t=divmod(entry,D)
            matrices[block][t]-=multiplier*value*(1+(pairs[t][0]==pairs[t][1]))
    assert all(definite(matrix) for matrix in matrices)
    return tree,len(matrices)

def main():
    if not __debug__:
        raise RuntimeError('Run without -O')
    assert len(trees(11))==len(set(trees(11)))==1842
    p,count=verify(HERE/'strongangle-1232-0_1_2_4_5.gz',1232,-1,[0,1,2,4,5])
    assert p==[0,1,1,1,4,5,6,6,8,9] and count==102
    print('whole-tree exclusion 1232:',p)
    print('Sources 0, 1, 2, 4, 5; positive-definite integer blocks:',count)
    for j in (7,10):
        p,count=verify(HERE/f'conditional-517-{j}-0_2.gz',517,j,[0,2])
        assert count==42
        print('Conditional exclusion 517, minimizing label',j,'positive-definite integer blocks',count)
    depths=[0]
    for parent in p:
        depths.append(depths[parent]+1)
    assert [j for j,d in enumerate(depths) if d>=4 and j not in (7,10)]==[8,9]
    print('Remaining possible minimizing labels for 517: 8, 9.')

if __name__=='__main__':
    main()
