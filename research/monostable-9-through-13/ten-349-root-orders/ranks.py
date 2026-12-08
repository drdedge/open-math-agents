"""Exact Gram-rank certificates for root orders extending the three prefixes."""
import gzip
import json
from functools import cache
from itertools import permutations
from pathlib import Path


def verify(rank,geometry,tree):
    here=Path(__file__).resolve().parent
    @cache
    def basis(p):
        fs=rank.forms(p,-1)+geometry(p)
        e=rank.unit
        for i,num,den in [(6,5,16),*[(i,49,200) for i in (7,8,9)]]:
            fs.append([-num*x-den*y for x,y in zip(rank.sym(e[0],e[0]),rank.sym(e[0],e[i]))])
        fs.append([196*x-25*y for x,y in zip(rank.sym(e[6],e[6]),rank.sym(e[0],e[0]))])
        return fs
    rank.base=basis
    duals=json.loads(gzip.decompress((here/'rank.gz').read_bytes()))
    for key,dual in duals.items():
        fs=rank.rows(tree,[((1,)+(0,)*9,tuple(map(int,key)))])
        assert rank.verify(fs,dual)
    survivors=[]
    for prefix in ('7689','7869','7896'):
        for tail in permutations('12345'):
            order=prefix+''.join(tail)+'0'
            if not any(order.startswith(key) for key in duals):
                survivors.append(order)
    assert len(survivors)==51
    print('Verified',len(duals),'Gram duals; 51 full weak orders pass the rank test.')
    return survivors
