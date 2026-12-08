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
sys.path.insert(0,str(research/"thirteen-five-all-controls"))
from nested import certify as nested_certify

def classify(pair):
    ctl=prep(pair,1024,removed_count=6)
    ns,faces,adj,data,raw,iv,_=ctl
    pts,W,M=sandwich.base.geom(ns,[dot(n,n) for n in ns]);vs=list(pts)
    masks=patterns(vs,faces)
    eligible=sorted(m for m in masks if m.bit_count()==6)
    h=sandwich.Hulls(vs,faces,ns,W,M,maximum_removed=max(m.bit_count() for m in masks))
    hit=set()
    for m in sorted(masks,key=lambda m:(-m.bit_count(),m)):
        if m.bit_count()<6:break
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
            if grid!=1024 and fine is None:fine=prep(pair,grid,removed_count=6)
            ok,n,cells=certify(ctl if grid==1024 else fine,m,depth,budget,True)
            if ok:stage=k;break
        if not stage:
            ok,n,cells=nested_certify(fine,m,24,10000,True)
            if ok:stage=4
        rows.append([m,len(edges),stage,n,cells])
    return rows

def main():
    import argparse
    sys.path.insert(0, str(D))
    from audit import audit
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--pair', nargs=2, type=int, metavar=('I','J'))
    parser.add_argument('--workers', type=int, default=2)
    args = parser.parse_args()
    pairs = list(combinations(range(14), 2))
    if args.pair:
        pair = tuple(args.pair)
        if pair not in pairs:
            parser.error('Expected 0 <= I < J < 14.')
        pairs = [pair]
    with ProcessPoolExecutor(max_workers=args.workers) as pool:
        jobs = {pool.submit(classify, pair): pair for pair in pairs}
        for job in as_completed(jobs):
            pair = jobs[job]
            path = D / 'ledgers' / ('%02d-%02d.json' % pair)
            rows = job.result()
            assert rows == json.loads(path.read_text()), pair
            print(pair, len(rows), [sum(r[2]==k for r in rows) for k in range(5)], flush=True)
    if not args.pair:
        report = audit()
        assert report['pairs'] == 91 and report['tested'] == 9036
        assert report['stage_counts'] == [0, 3448, 5563, 15, 10]
        print(json.dumps({k:v for k,v in report.items() if k!='checked'}))


if __name__ == '__main__':
    main()
