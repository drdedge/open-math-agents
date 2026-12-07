"""Replay a rational SDP infeasibility certificate exactly, with admissible row provenance."""
from check import *
from basis import cleaner
def verify(data):
    j=data['j'];name=data['name']
    keys,eq,ineq,pos=model(j,name)
    ineq=[dict(r) for r in sorted(set(tuple(sorted(r.items())) for r in ineq))]
    accum=[0]*(len(keys)*45)
    for w,kind,index,*direction in data['terms']:
        assert type(w)==int and type(index)==int and index>=0
        if kind==0:
            assert not direction
            r=eq[index]
        elif kind==1:
            assert not direction and w>=0
            r=ineq[index]
        else:
            assert kind==2 and w>=0 and len(direction)==1
            v=direction[0]
            assert len(v)==9 and all(type(n)==int for n in v)
            h=pos[index]
            r=cleaner({45*k+t:z*v[a]*v[b]*(1 if a==b else 2)
                for k,z in h.items() for t,(a,b) in enumerate(tri)})
        for i,z in r.items():accum[i]+=w*z
    gap=-accum[0]-12*sum(abs(t) for t in accum[1:])
    assert gap>0
    print('checked exclusion',j,name,len(data['terms']),'terms, residual gap',gap)
if __name__=='__main__':
    for f in sys.argv[1:]:verify(json.loads(gzip.decompress(Path(f).read_bytes())))
