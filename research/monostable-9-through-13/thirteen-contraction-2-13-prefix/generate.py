"""Continue verified endpoint deletion trees over an arbitrary polar edge."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from model import *
from branches import verify
import cover,endpoint_seed,certify,json,lzma,argparse
from intervals import original_edges

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('i',type=int);ap.add_argument('j',type=int)
    ap.add_argument('--start',type=int,choices=(0,1),default=0)
    ap.add_argument('--end',type=F)
    ap.add_argument('--step',type=F,default=F(1,16))
    ap.add_argument('--output',type=Path)
    args=ap.parse_args()
    edge=args.i,args.j
    assert edge in original_edges()
    out=(args.output or HERE/'runs'/f'{edge[0]}-{edge[1]}').resolve()
    out.mkdir(parents=True,exist_ok=True)
    certify.__file__=str(out/'search.py')
    cover.DIR=out;cover.edge=edge;cover.make=make;endpoint_seed.edge=edge
    seed=endpoint_seed.seed_at(args.start)
    pos=F(args.start);sgn=1 if pos==0 else -1
    end=args.end if args.end is not None else 1-pos
    assert (end-pos)*sgn>0 and 0<=end<=1
    step=args.step
    while pos!=end:
        step=min(step,abs(end-pos));a,b=sorted((pos,pos+sgn*step))
        prefix=f'cover-{a.numerator}-{a.denominator}-{b.numerator}-{b.denominator}'
        known=out/(prefix+'.split')
        if known.exists():step/=2;continue
        candidate_log=out/'affine-candidates.jsonl'
        before=candidate_log.stat().st_size if candidate_log.exists() else 0
        seed_out=cover.cover(a,b,seed)
        if seed_out is None:
            from witness import recover
            if not candidate_log.exists() or candidate_log.stat().st_size<=before:
                raise RuntimeError('Search failed without a candidate to examine')
            last=json.loads(candidate_log.read_text().splitlines()[-1])
            if recover(edge,(a+b)/2,last,out):return
            if step<=F(1,8192):
                print('Unresolved',a,b,flush=True);return
            known.write_text('Midpoint candidate did not verify. Bisect for stronger enclosures.\n')
            step/=2
            print('bisect',a,b,flush=True);continue
        pos+=sgn*step;seed=seed_out
        if step<args.step and ((pos-F(args.start))/(2*step)).denominator==1:
            step=min(args.step,2*step)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    main()
