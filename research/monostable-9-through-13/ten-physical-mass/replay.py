"""Replay all weak Gram witnesses and physical-mass obstructions using rational arithmetic."""
import sys,json
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from physical import P,PARAM,exact_check,rows,F
from weak import tree_check,weak
from shared import verify as verify_shared
def main():
    if not __debug__:raise RuntimeError('Run without -O.')
    data=json.loads((P/'weak.json').read_text());assert set(map(int,data))==set(PARAM)
    for key in PARAM:
        verify_shared(key,json.loads((P/'shared.json').read_text())[str(key)])
        tree_check(key);w=data[str(key)];assert len(w)==10
        for h,z in enumerate(w):weak(key,h,z)
        print('all ten independent capped sources and tree rows verified',key)
        if key==349:
            separate=json.loads((P/'single349.json').read_text())
            for h in range(10):
                n,rs=rows(key,[h],2);q=list(map(F,separate[str(h)]));assert len(q)==n
                assert all(sum(c*q[i] for i,c in r.items())>=t for r,t in rs)
            labs,proof=json.loads((P/'pair349.json').read_text());assert labs==[0,1]
            print(key,'all ten individual section-mass models feasible, shared pair',labs,'excluded with gap',exact_check(key,labs,2,proof))
        for n in ([10] if key==349 else [1,10]):
            labels=[0] if n==1 else list(range(10));proof=json.loads((P/f'exclude-{key}-{n}-2.json').read_text())
            gap=exact_check(key,labels,2,proof);print(key,n,'physical source(s), rational exclusion, normalized gap',gap)
if __name__=='__main__':main()
