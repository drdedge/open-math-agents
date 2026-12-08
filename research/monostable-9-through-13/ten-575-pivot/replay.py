"""Conditional projection and mandatory opposite-source mass on ten-facet tree 575."""
from fractions import Fraction as F
import gzip
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT / 'ten-all-source'), str(ROOT / 'eleven-face'), str(ROOT / 'nine-weighted')]
import verify_cap as g
from shape205 import cosine
from verify import trees

def dual(path, tree, x, n, j, sources):
    data = json.loads(gzip.decompress(path.read_bytes()))
    assert data['parents'] == tree and data['omit'] is True and data['labels'] == sources
    assert [data['p'], data['x'], data['n']] == [4,x,n]
    forms = g.forms(tree, j)
    row = [0]*g.D
    row[g.col(4,x)], row[g.col(4,4)], row[g.col(x,x)] = -200, 22-4*n, 22
    forms.append(row)
    count, eq = g.equalities(sources)
    assert len(data['weights']) == count and len(data['equal']) == len(eq)
    mats = []
    for w in data['weights']:
        assert len(w) == len(forms) and all(type(v) is int and v >= 0 for v in w)
        mats.append([-2*sum(v*f[t] for v,f in zip(w,forms)) for t in range(g.D)])
    for v, linear in zip(data['equal'], eq):
        assert type(v) is int
        for i,c in linear.items():
            b,t = divmod(i,g.D)
            mats[b][t] -= v*c*(1 + (g.pairs[t][0] == g.pairs[t][1]))
    assert all(map(g.definite,mats))
    return count

def upper():
    def atan(q):
        s = sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(8))
        return s,s+F(1,17*q**17)
    al,au = atan(5)
    bl,bu = atan(239)
    assert F(314159265,10**8) < 16*al-4*bu <= 16*au-4*bl < F(314159266,10**8)
    c,s = cosine(6),cosine(84)
    sec,tan = 1/c[0],s[0]/c[1]
    assert s[1]/c[0] < F(11,100)
    shallow = F(28,100)
    assert sec*cosine(F(174,4))[1]**4 < shallow
    bound = shallow
    for j in range(1800):
        lo,hi = F(j,10),F(j+1,10)
        f = -cosine(hi)[0] - tan*min(cosine(abs(90-lo))[0], cosine(abs(90-hi))[0])
        norm = cosine(lo/4)[1]**4
        one = norm*max(0,f,(f+sec)/2)
        two = norm*max(0,(3*f+sec)/2)
        bound = max(bound,(10*one+17*shallow)/27,(10*two+7*shallow)/27)
    assert bound < F(1,3)
    return bound

def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    tree = []
    def visit(node,p):
        for child in node:
            tree.append(p)
            visit(child,len(tree))
    visit(trees(10)[575],0)
    assert tree == [0,1,2,1,4,5,6,7,8]
    for x,n,labels in [(0,28,[0,1,4]),(1,28,[0]),(2,28,[0,1,4]),(3,60,[0,1,4])]:
        b = dual(HERE / f'exterior-{x}.gz',tree,x,n,-1,labels)
        print('Exterior',x,'tilted upper',F(n,100),'PD blocks',b)
    bound = upper()
    minimum = (F(1,3)-bound)/(F(60,100)-F(28,100))
    print('Clipped mean upper',bound,'< 1/3')
    assert minimum > F(1,180)
    print('Source coefficient mu[4,3] > 1/180 and physical facet mass H[3] > 1/720.')
    b = dual(HERE / 'root-6.gz',tree,3,28,6,[0,1,4])
    print('Root projection minimizer 6 excluded:',b,'integer PD blocks.')
    depth = [0]
    for p in tree:
        depth.append(depth[p]+1)
    assert [i for i,d in enumerate(depth) if d>=4 and i!=6] == [7,8,9]
    print('Remaining root minimizers on tree 575: 7, 8, 9.')
    sys.path.insert(0,str(HERE))
    from inclination import check
    check(bound)


if __name__ == '__main__':
    main()
