from pathlib import Path
import json,sys
from itertools import combinations
from concurrent.futures import ProcessPoolExecutor,as_completed
D=Path(__file__).resolve().parent
research=D.parent
sys.path.insert(0,str(research/'thirteen-five-polarized-pilot'))
from five_cone import prep,certify,sandwich,dot
from five_bounds import piece
from all_patterns import patterns

def classify(pair):
    ctl=prep(pair,1024)
    ns,faces,adj,data,raw,iv,_=ctl
    pts,W,M=sandwich.base.geom(ns,[dot(n,n) for n in ns]);vs=list(pts)
    masks=patterns(vs,faces)
    eligible=sorted(m for m in masks if m.bit_count()==5)
    h=sandwich.Hulls(vs,faces,ns,W,M,maximum_removed=max(m.bit_count() for m in masks))
    hit=set()
    for m in sorted(masks,key=lambda m:(-m.bit_count(),m)):
        if m.bit_count()<5:break
        sub=[s for s in eligible if m&s==s and s not in hit]
        if sub and len(h.check(tuple(i for i in range(20) if m>>i&1)))>=2:hit.update(sub)
    h.reset()
    rows=[];fine=None
    for m in eligible:
        g=tuple(i for i in range(20) if m>>i&1)
        edges,tets,active=piece(faces,adj,g)
        rays=[ray for ray,(pos,neg) in raw.items() if not(pos&~m or neg&m)]
        f=tuple(map(sum,zip(*rays)))
        gaps=[dot(f,v) for v in iv]
        assert all(gaps) and all((x>0)==bool(m>>i&1) for i,x in enumerate(gaps))
        if m in hit:rows.append([m,len(edges),1,0,0]);continue
        stage=0;n=cells=0
        for k,grid,depth,budget in [(2,1024,12,1600),(3,65536,28,20000)]:
            if grid!=1024 and fine is None:fine=prep(pair,grid)
            ok,n,cells=certify(ctl if grid==1024 else fine,m,depth,budget,True)
            if ok:stage=k;break
        rows.append([m,len(edges),stage,n,cells])
    return rows

def main():
    if not __debug__:raise RuntimeError('Run with assertions enabled.')
    gen='--generate' in sys.argv
    out=D/'ledgers'
    if gen:out.mkdir(exist_ok=True)
    pairs=list(combinations(range(14),2))
    if gen:pairs=[ij for ij in pairs if not (out/('%02d-%02d.json'%ij)).exists()]
    with ProcessPoolExecutor(max_workers=3) as pool:
        futures={pool.submit(classify,ij):ij for ij in pairs}
        for f in as_completed(futures):
            ij=futures[f];rows=f.result()
            path=out/('%02d-%02d.json'%ij)
            if gen:
                tmp=path.with_suffix('.tmp')
                tmp.write_text('[\n'+',\n'.join(json.dumps(r,separators=(',',':')) for r in rows)+'\n]\n');tmp.replace(path)
            else:assert rows==json.loads(path.read_text()),ij
            print(ij,len(rows),[sum(r[2]==k for r in rows) for k in range(4)],flush=True)
    ledger=[r for ij in combinations(range(14),2) for r in json.loads((out/('%02d-%02d.json'%ij)).read_text())]
    counts=[sum(r[2]==k for r in ledger) for k in range(4)]
    assert len(ledger)==8867 and counts[1]==5197
    from nested import certify as nested_certify
    extra=json.loads((D/'supplement.json').read_text())
    pending=[[*ij,r[0]] for ij in combinations(range(14),2) for r in json.loads((out/('%02d-%02d.json'%ij)).read_text()) if r[2]==0]
    assert [r[:3] for r in extra]==pending
    yes=0
    for i,j,m,ok,boxes,cells in extra:
        assert nested_certify(prep((i,j),65536),m,24,10000,True)==(ok,boxes,cells)
        yes+=ok
    print(json.dumps(dict(pairs=91,masks=len(ledger),hull=counts[1],cone_shallow=counts[2],cone_deep=counts[3],nested=yes,open=counts[0]-yes,certified=len(ledger)-counts[0]+yes)),flush=True)
if __name__=='__main__':main()
