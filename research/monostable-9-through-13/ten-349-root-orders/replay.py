"""Exact tilted Gram duals for the three remaining shallow interleavings."""
import gzip
import json
import runpy
import sys
from fractions import Fraction as F
from pathlib import Path

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/'ten-395-tilted-orders'))
from replay import first_moment_model, trees
from cov import certify,col,raw
from foot import coord


def model(prefix):
    order=list(map(int,prefix))
    n,eq,rows,groups,old=first_moment_model(trees[349],7,[0],order)
    horizontal=n
    n+=9*horizontal//55
    def projection(w,i):
        return {} if i==0 else {horizontal+9*(j//55)+i-1:c for j,c in w.items()}
    def extend(s):
        return [*s,*[projection(s[0],i) for i in range(10)],s[0]]
    X=extend([coord(i) for i in range(55)])
    cones=[(11,extend(s)) for _,s in [(10,X[:55]),*old]]
    def block(row):
        return extend([coord(55*row+i) for i in range(55)])
    weights={}
    start=1
    for h in (-1,0):
        for k in range(10):
            if k!=h:
                weights[h,k]=block(start)
                start+=1
        group={k:A for (source,k),A in weights.items() if source==h}
        for j in range(1,10):
            eq.append(raw((-1,X[55+j]),*[(1,A[55+j]) for A in group.values()]))
        target=[(1,X[55+h])] if h>=0 else []
        eq.append(raw(*target,*[(1 if h<0 else 3,A[55+k]) for k,A in group.items()]))
    def matrix(terms):
        return [raw(*[(c,A[i]) for c,A in terms]) for i in range(66)]
    leaves=(7,8,9)
    M=[weights[0,i] for i in leaves]
    H=[weights[-1,i] for i in leaves]
    extra=[matrix([(-F(341,456),X),*[(1,A) for A in M]]),
           matrix([(-F(1,3),X),*[(1,A) for A in H]])]
    for subset in ((7,8),(7,9),(8,9),(6,7,8,9),(7,8,9)):
        for z in (F(2,3),F(3,4)):
            extra.append(matrix([(4*z**4/3,X),
                                 *[(5-16*z/3,weights[-1,i]) for i in subset],
                                 *[(-1,weights[0,i]) for i in subset]]))
    shape=[v for v in rows if all(k<55 for k in v)]
    for s in extra:
        cones.append((11,s))
        for q in shape:
            rows.append(raw(*[(c,s[i]) for i,c in q.items()]))
    caps=[0,*([F(553,2000)]*4),F(1,4),F(27,100),*([F(705,2000)]*3)]
    for _,s in cones:
        w=s[0]
        for i,c in enumerate(caps[1:],1):
            rows.append(raw((c,w),(1,s[col(0,i)]),(F(1,2),s[55+i])))
        for i in leaves:
            rows.append(raw((-F(39,140),w),(-1,s[col(0,i)]),(-F(1,2),s[55+i])))
        for j,sign,b in [(col(0,6),-1,F(5,16)),(61,1,F(13,100)),(60,1,0),(col(6,6),1,F(5,14)**2)]:
            rows.append(raw((sign,s[j]),(-b,w)))
        rows.append(raw((1,s[col(0,9)]),(-1,s[col(0,8)])))
    return n,eq,rows,groups,cones


def main():
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    runpy.run_path(str(here/'leaf_height.py'))['main']()
    runpy.run_path(str(here/'ancestors.py'))['main']()
    T=F(1,3)
    assert 0 < 5*T-F(341,456) and (5*T-F(341,456))**3 < 64*T**4
    assert F(16,3)**3*T < 5**3  # derivative of the subset bound is positive up to T.
    print('The three leaf cones contain more than one third of the volume.')
    for prefix in ('765','7685','7865'):
        dual=json.loads(gzip.decompress((here/f'prefix-{prefix}.gz').read_bytes()))
        assert certify(model(prefix),dual)
        print('Excluded weak prefix',prefix)
    from itertools import permutations
    possible=[]
    for p in permutations('56789'):
        z=''.join(p)
        if z[0]!='7' or z.index('8')>z.index('9') or z.index('6')>z.index('5'):
            continue
        if not z.startswith(('765','7685','7865')):
            possible.append(z[:4])
    assert sorted(set(possible))==['7689','7869','7896']
    print('The only possible bottom-four weak orders are 7689, 7869 and 7896.')
    from replay import rank,geometry
    orders=runpy.run_path(str(here/'ranks.py'))['verify'](rank,geometry,trees[349])
    orders=[o for o in orders if all(o.index('5')<o.index(j) for j in '134')]
    assert len(orders)==42
    print('The strict sign of z5 and positive heights of 1, 3 and 4 leave 42 orders.')
    for path in sorted(here.glob('refine-*.gz')):
        prefix=path.stem.split('-')[1]
        assert certify(model(prefix),json.loads(gzip.decompress(path.read_bytes())))
        orders=[o for o in orders if not o.startswith(prefix)]
        print('Excluded weak prefix',prefix)
    assert orders==json.loads((here/'remaining.json').read_text())
    print(len(orders),'full weak root-projection orders remain.')


if __name__=='__main__':
    main()
