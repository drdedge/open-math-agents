"""Reject exact neighborhoods using the gradient of one pairwise minimum."""
import json
import lzma
from fractions import Fraction as F
from pathlib import Path

HERE=Path(__file__).resolve().parent


def proof(A,c):
    S=c['sources']
    assert len(S)==len(set(S))==2 and all(0<=i<len(A) for i in S)
    den=c['den']
    assert den>0
    free=[j for j in range(len(A)) if j not in S]
    v=[F(x,den) for x in c['v']]
    y=[[F(x,den) for x in row] for row in c['y']]
    alpha=[[F(x,den) for x in row] for row in c['alpha']]
    assert len(v)==len(A[0]) and len(y)==len(alpha)==2
    assert all(len(row)==len(v)+1 for row in y)
    assert all(len(row)==len(free) and min(row)>=0 for row in alpha)
    av=[sum(t*q for t,q in zip(v,a)) for a in A]
    assert all(sum(row[l] for row in alpha)>=1+3*av[j] for l,j in enumerate(free))
    U=max(av[i] for i in S)
    for h,i in enumerate(S):
        b,*u=y[h]
        au=[sum(t*q for t,q in zip(u,a)) for a in A]
        U+=b-au[i]/3
        for j in range(len(A)):
            if j!=i:
                coef=alpha[h][free.index(j)] if j in free else 0
                U+=F(10,27)*max(0,coef-b-au[j])
    L=4*sum(map(abs,v))+F(4,3)*sum(abs(t) for row in y for t in row[1:])
    assert U<0 and L>0
    radius=-U/(2*L)
    assert U+L*radius<0
    return radius


def main():
    remaining=json.loads((HERE.parent/'remaining-ten.json').read_text())
    folders={'planar-data':HERE.parent/'ten-all-source/planar-data',
             'space-data':HERE.parent/'ten-gram-supports/space-data'}
    expected={(kind,int(p.stem)) for kind,folder in folders.items() for p in folder.glob('*.json')
              if json.loads(p.read_text())[0] in remaining}
    data=json.loads(lzma.decompress((HERE/'duals.json.xz').read_bytes()))
    assert {(k,i) for k,i,_ in data}==expected and len(expected)==len(data)==50
    radii=[]
    for kind,index,certificate in data:
        _,raw=json.loads((folders[kind]/f'{index}.json').read_text())
        scale=max(abs(z) for a in raw for z in a)
        A=[[F(z,scale) for z in row] for row in raw]
        radii.append(proof(A,certificate))
    assert min(radii)>F(1,1000000)
    print('Fifty pair-gradient duals verified. Smallest certified coordinate radius:',min(radii))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    main()
