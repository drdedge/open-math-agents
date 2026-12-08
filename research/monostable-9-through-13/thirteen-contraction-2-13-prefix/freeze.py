"""Independently verify and freeze a contiguous span of completed intervals."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from replay import check,F,json,lzma
from tempfile import TemporaryDirectory
import shutil,argparse


def name(a,b):
    return f'cover-{a.numerator}-{a.denominator}-{b.numerator}-{b.denominator}.xz'


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    ap=argparse.ArgumentParser()
    ap.add_argument('i',type=int);ap.add_argument('j',type=int)
    ap.add_argument('source',type=Path);ap.add_argument('target',type=Path)
    ap.add_argument('--start',type=F,default=F(0));ap.add_argument('--end',type=F,default=F(1))
    args=ap.parse_args()
    edge=args.i,args.j
    assert 0<=args.start<args.end<=1 and not args.target.exists()
    candidates={}
    for p in args.source.glob('cover-*.xz'):
        m,n,j,k=map(int,p.stem.split('-')[1:]);a,b=F(m,n),F(j,k)
        if a<args.start or b>args.end:continue
        roots=json.loads(lzma.decompress(p.read_bytes()))
        if set(roots)=={str(i) for i in range(13)}:candidates.setdefault(a,[]).append(b)
    def path(pos):
        if pos==args.end:return []
        for b in sorted(candidates.get(pos,[]),reverse=True):
            rest=path(b)
            if rest is not None:return [(pos,b)]+rest
        return None
    intervals=path(args.start);assert intervals is not None,'Gap in completed certificates'
    rows=[];log=[]
    staging=args.source.parent if args.source.stat().st_dev==args.target.parent.stat().st_dev else args.target.parent
    with TemporaryDirectory(dir=staging) as temporary:
        root=Path(temporary)/'verified';root.mkdir()
        for a,b in intervals:
            file=name(a,b)
            shutil.copy2(args.source/file,root/file)
            count=check(edge,a,b,root/file)
            rows.append([str(a),str(b),count])
            line=f'[{a},{b}] 13 roots, {count} distinct circuit supports'
            print(line,flush=True);log.append(line)
        total=sum(r[2] for r in rows);span=[str(args.start),str(args.end)]
        line=f'Edge {edge}, span {span}, {len(rows)*13} interval/root cases, {total} interval-specific circuit supports.'
        print(line,flush=True);log.append(line)
        (root/'REPLAY.txt').write_text('\n'.join(log)+'\n')
        (root/'manifest.json').write_text(json.dumps(dict(edge=edge,span=span,intervals=rows),indent=2)+'\n')
        for file in ('model.py','replay.py','witness.py','generate.py','freeze.py'):
            shutil.copy2(Path(__file__).with_name(file),root/file)
        source_readme=Path(__file__).with_name('README.md').read_text()
        headline=(f'# Reshetov contraction {edge} under all invertible affine maps\n\n'
                  f'Every homogeneous solid on the closed parameter interval [{args.start},{args.end}] '
                  'has at least two strictly stable facets after every invertible affine transformation. '
                  f'The replay checks {len(rows)} intervals, {len(rows)*13} interval/root cases '
                  f'and {total:,} interval-specific circuit supports. '
                  'Facet labels follow the zero-based published plane list.\n\n'
                  'Run `python -IBS replay.py` from this directory to verify the frozen proof.\n\n')
        (root/'README.md').write_text(headline+source_readme[source_readme.index('## Interval checks'):])
        root.rename(args.target)
