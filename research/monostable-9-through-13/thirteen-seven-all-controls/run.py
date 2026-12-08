"""Exact size-ordered cutting-plane search. Run with assertions enabled."""
import argparse
import ast
from collections import Counter
from concurrent.futures import ProcessPoolExecutor, as_completed
import fcntl
from itertools import combinations
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
RESEARCH = HERE.parent
sys.path.insert(0, str(RESEARCH/'thirteen-five-polarized-pilot'))
from five_cone import certify, dot, prep, sandwich
from all_patterns import patterns
from five_bounds import piece
sys.path.insert(0, str(RESEARCH/'thirteen-five-all-controls'))
from nested import certify as nested_certify

PAIRS = list(combinations(range(14), 2))
ORDER = [(9, 10), (0, 2)] + [p for p in PAIRS if p not in ((9, 10), (0, 2))]
SIZES = (7,)
OUTPUT = HERE


def expected_counts():
    counts = {}
    source = RESEARCH/'thirteen-four-vertex-cuts/ALL-SANDWICH.txt'
    for line in source.read_text().splitlines():
        match = re.fullmatch(r'(\(\d+, \d+\)) (\[.*\]) of (\[.*\])', line)
        if match:
            pair, hits, candidates = map(ast.literal_eval, match.groups())
            for size in SIZES:
                counts[pair,size] = dict(hits).get(size,0), dict(candidates).get(size,0)
    assert len(counts) == len(PAIRS) * len(SIZES)
    return counts


EXPECTED = expected_counts()


def sample(normals, points, plane, mask):
    """Compute strict projection margins after exact integration about an interior point."""
    ns = list(normals) + [plane[:3]]
    offsets = [dot(n,n) for n in normals] + [-plane[3]]
    retained = [p for i,p in enumerate(points) if not (mask >> i & 1)]
    origin = tuple(sum(xs)/len(retained) for xs in zip(*retained))
    hs = [b-dot(n,origin) for n,b in zip(ns,offsets)]
    assert min(hs) > 0
    vertices, weight, moment = sandwich.base.geom(ns,hs)
    center = tuple(x/weight for x in moment)
    distances = [b-dot(n,center) for n,b in zip(ns,hs)]
    assert min(distances) > 0 and len(ns)==13
    gaps = [min(dot(n,n)*distances[j]-dot(n,m)*distances[i]
                for j,m in enumerate(ns) if i!=j) for i,n in enumerate(ns)]
    stable = [i for i,g in enumerate(gaps) if g>0]
    return dict(mask=mask, plane=list(plane), centroid=[str(x+y) for x,y in zip(center,origin)],
                vertex_count=len(vertices), min_clearances=list(map(str,gaps)),
                stable=stable, boundary=[i for i,g in enumerate(gaps) if g==0],
                nondegenerate_one_stable=len(stable)==1 and all(g!=0 for g in gaps))


def classify(pair,size, fresh=False):
    rough = prep(pair,1024,removed_count=size)
    normals, faces, adj, _, rays, vertices, _ = rough
    points, weight, moment = sandwich.base.geom(normals,[dot(n,n) for n in normals])
    masks = patterns(list(points), faces)
    eligible = sorted(m for m in masks if m.bit_count()==size)
    hull = sandwich.Hulls(list(points),faces,normals,weight,moment,
                          maximum_removed=max(m.bit_count() for m in masks))
    hit = set()
    for m in sorted(masks,key=lambda m:(-m.bit_count(),m)):
        if m.bit_count()<size:
            break
        subs = [s for s in eligible if s&m==s and s not in hit]
        if subs and len(hull.check(tuple(i for i in range(20) if m>>i&1)))>=2:
            hit.update(subs)
    hull.reset()
    assert (len(hit),len(eligible)) == EXPECTED[pair,size]
    known = {}
    if pair == (9,10) and not fresh:
        path = RESEARCH/'thirteen-large-cuts-09-10'/f'size-{size}.json'
        known = {m:(s,n,c) for m,s,n,c in json.loads(path.read_text())}
        assert sorted(known)==eligible and {m for m in known if known[m][0]==1}==hit
        assert all(1<=s<=4 for s,n,c in known.values())
    rows = []
    samples = []
    fine = None
    for mask in eligible:
        group = tuple(i for i in range(20) if mask>>i&1)
        edges, _, _ = piece(faces,adj,group)
        generators = [r for r,(pos,neg) in rays.items() if not(pos & ~mask or neg & mask)]
        plane = tuple(map(sum,zip(*generators)))
        signs = [dot(plane,v) for v in vertices]
        assert all(signs) and all((s>0)==bool(mask>>i&1) for i,s in enumerate(signs))
        if known:
            stage,nodes,cells = known[mask]
        elif mask in hit:
            stage,nodes,cells = 1,0,0
        else:
            ok,nodes,cells = certify(rough,mask,12,1600,True)
            stage = 2
            if not ok:
                fine = fine or prep(pair,65536,removed_count=size)
                ok,nodes,cells = certify(fine,mask,28,20000,True)
                stage = 3
            if not ok:
                ok,nodes,cells = nested_certify(fine,mask,24,10000,True)
                stage = 4
            if not ok:
                stage = 0
                samples.append(sample(normals,points,plane,mask))
        rows.append([mask,len(edges),stage,nodes,cells])
    return dict(pair=pair,size=size,rows=rows,unresolved_samples=samples)


def path(pair,size):
    return OUTPUT/'ledgers'/f'size-{size}'/('%02d-%02d.json'%pair)


def status(size):
    counts = Counter()
    done = 0
    witnesses = []
    for pair in PAIRS:
        p = path(pair,size)
        if p.exists():
            record = json.loads(p.read_text())
            assert tuple(record['pair'])==pair and record['size']==size
            counts.update(r[2] for r in record['rows'])
            witnesses.extend([*pair,s['mask']] for s in record['unresolved_samples']
                             if s['nondegenerate_one_stable'])
            done += 1
    return dict(size=size,pairs=done,masks=sum(counts.values()),
                stages=[counts[s] for s in range(5)],upper_bound_candidates=witnesses)


def main():
    global OUTPUT
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    parser = argparse.ArgumentParser()
    parser.add_argument('--workers',type=int,choices=(1,2,3),default=2)
    parser.add_argument('--status',action='store_true')
    parser.add_argument('--verify',nargs=3,type=int,metavar=('I','J','SIZE'))
    parser.add_argument('--resume-dir',type=Path,help='Separate directory for ongoing results')
    args = parser.parse_args()
    if args.resume_dir:
        OUTPUT = args.resume_dir.resolve()
        if OUTPUT == HERE or HERE in OUTPUT.parents:
            parser.error('Choose a resume directory outside the fixed checkpoint.')
        OUTPUT.mkdir(parents=True,exist_ok=True)
    if args.status:
        print(json.dumps([status(s) for s in SIZES]))
        return
    if args.verify:
        i,j,size = args.verify
        saved = json.loads(path((i,j),size).read_text())
        result = classify((i,j),size,fresh=True)
        assert json.loads(json.dumps(result))==saved
        print('verified',i,j,size,len(saved['rows']),sorted(Counter(r[2] for r in saved['rows']).items()))
        return
    if not args.resume_dir:
        manifest = json.loads((HERE/'manifest.json').read_text())
        pairs = [tuple(p) for p in manifest['pairs']]
        assert pairs==sorted(set(pairs)) and len(pairs)<=len(PAIRS)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            jobs = {pool.submit(classify,p,7,True):p for p in pairs}
            for job in as_completed(jobs):
                pair = jobs[job]
                assert json.loads(json.dumps(job.result())) == json.loads(path(pair,7).read_text())
                print('verified', pair, flush=True)
        return
    with (OUTPUT/'run.lock').open('a') as lock:
        fcntl.flock(lock,fcntl.LOCK_EX|fcntl.LOCK_NB)
        source = HERE/'ledgers/size-7'
        for saved in source.glob('*.json'):
            dest = OUTPUT/'ledgers/size-7'/saved.name
            dest.parent.mkdir(parents=True,exist_ok=True)
            if dest.exists():
                assert json.loads(dest.read_text())==json.loads(saved.read_text())
            else:
                tmp = dest.with_suffix('.tmp')
                tmp.write_bytes(saved.read_bytes())
                tmp.replace(dest)
        with ProcessPoolExecutor(max_workers=args.workers) as pool:
            for size in SIZES:
                path(ORDER[0],size).parent.mkdir(parents=True,exist_ok=True)
                jobs = {pool.submit(classify,pair,size):pair for pair in ORDER if not path(pair,size).exists()}
                for job in as_completed(jobs):
                    pair = jobs[job]
                    result = job.result()
                    dest = path(pair,size)
                    tmp = dest.with_suffix('.tmp')
                    with tmp.open('w') as stream:
                        json.dump(result,stream,separators=(',',':'))
                        stream.write('\n')
                        stream.flush()
                        os.fsync(stream.fileno())
                    tmp.replace(dest)
                    print(pair,json.dumps(status(size)),flush=True)
                summary = status(size)
                assert summary['pairs']==91 and summary['masks']==sum(EXPECTED[p,size][1] for p in PAIRS)
                print('size complete',json.dumps(summary),flush=True)


if __name__=='__main__':
    main()
