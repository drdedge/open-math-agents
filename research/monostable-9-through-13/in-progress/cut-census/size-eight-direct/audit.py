"""Cross-check the complete size-eight mask list and both fans at each strict representative."""
import importlib.util,json,sys
from pathlib import Path
from collections import Counter
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from run import prep,dot,sandwich,patterns,EXPECTED,RESEARCH
file=RESEARCH/'thirteen-ten-cut-00-02/replay.py'
spec=importlib.util.spec_from_file_location('direct_fan_verifier',file)
module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    for name in sys.argv[1:]:
        record=json.loads((HERE/name).read_text())
        pair=tuple(record['pair']);size=record['size']
        assert size==8 and record['method']=='retained-fan and removed-cap projected bounds'
        rows=record['rows']
        ns,faces,adj,_,rays,iv,_=prep(pair,1024,size)
        points,W,M=sandwich.base.geom(ns,[dot(n,n) for n in ns])
        all_masks=sorted(m for m in patterns(list(points),faces) if m.bit_count()==size)
        assert [r[0] for r in rows]==all_masks
        count=Counter(r[2] for r in rows)
        assert (count[1],len(rows))==EXPECTED[pair,size]
        for m,e,*_ in rows:
            group=tuple(i for i in range(20) if m>>i&1)
            generators=[r for r,(pos,neg) in rays.items() if not(pos&~m or neg&m)]
            plane=tuple(map(sum,zip(*generators)))
            signs=[dot(plane,p) for p in iv]
            assert all(signs) and all((s>0)==bool(m>>i&1) for i,s in enumerate(signs))
            assert e==module.verify_fan(points,faces,adj,group,signs,W,M)
        print(pair,len(rows),[count[k] for k in range(5)],'cap and retained volumes and moments verified',flush=True)
if __name__=='__main__':main()
