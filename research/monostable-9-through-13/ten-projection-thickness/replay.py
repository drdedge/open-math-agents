"""Uniform projected-centroid separation with exact rational polygon moments."""
from pathlib import Path
import json,sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from probe import F, dot, polygon, moments, tria, area, src, det, sub
w=(-5,-1)
ids=(112,113,114,142,216,217,218,255,256,257,272,273,274,276,278,279,280,281,282,283,284,285,324,341,347,349,350,351,352,375,395,396,431,432,706,707,712,713,715,716,717,718)
def main():
    if not __debug__:raise RuntimeError('Enable assertions for this replay.')
    assert set(ids)=={int(p.stem) for p in src.glob('*.json')}
    worst=1
    for k in ids:
        raw=json.loads((src/f'{k}.json').read_text())[1]
        P=polygon(raw)
        assert all(det(sub(P[(i+1)%len(P)],P[i]),sub(P[(i+2)%len(P)],P[(i+1)%len(P)]))>0 for i in range(len(P)))
        pos,W,u=moments(P,w)
        assert pos>F(7,5)*W>0
        alpha=min((1-dot(a,u))/max(1-dot(a,q) for q in P) for a in raw)
        assert 0<alpha<1
        width=max(dot(w,q) for q in P)-min(dot(w,q) for q in P)
        lower=alpha*(pos-W)/(sum(area(T) for T in tria(P))*width)
        worst=min(worst,lower)
        print(k,len(P),'projection vertices; separation exceeds',int(lower*1000000),'millionths of width.')
    assert worst>F(1453,10**6)
    print('Minimum normalized separation exceeds',int(worst*1000000),'millionths of width, over all 42 polygons.')
if __name__=='__main__':main()
