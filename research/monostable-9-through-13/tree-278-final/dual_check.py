"""Replay a rational SDP infeasibility certificate exactly, with admissible row provenance."""
from check import *
from basis import cleaner
def accumulate(data):
    import moment_base
    assert type(data['tree']) is int and 0<=data['tree']<len(moment_base.TREES)
    moment_base.PHASE=data.get('phase',[])
    moment_base.CUBIC=data.get('cubic',[])
    moment_base.SIGNEDWALL=data.get('signedwall',[])
    moment_base.PRODUCTS=data.get('products',[])
    moment_base.RANGEPICKS=data.get('rangepicks',[])
    moment_base.ANCESTOR=data.get('ancestor',False)
    moment_base.SHARPRES=data.get('sharpres',False)
    moment_base.GPHASE=data.get('gphase',[])
    moment_base.TREE=data['tree']
    moment_base.EXTRA=data.get('extra',[])
    moment_base.CUT4=data.get('cut4',[])
    moment_base.MORE=data.get('more',False)
    moment_base.PAIR=data.get('pair',False)
    moment_base.ORDER=data.get('order',[])
    moment_base.BOTH=data.get('both',False)
    if moment_base.MORE:
        from ray205_check import check as check_rays
        check_rays()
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
        elif kind==2:
            assert kind==2 and w>=0 and len(direction)==1
            v=direction[0]
            assert len(v)==9 and all(type(n)==int for n in v)
            h=pos[index]
            r=cleaner({45*k+t:z*v[a]*v[b]*(1 if a==b else 2)
                for k,z in h.items() for t,(a,b) in enumerate(tri)})
        elif kind==3:
            assert kind==3 and w>=0 and len(direction)==1
            v=direction[0]
            assert len(v)==18 and all(type(n)==int for n in v)
            blocks=[(k,h) for h in map(int,name.split('_')[0][1:]) for k in range(9) if k!=h]
            face,h=blocks[index]
            bs=[keys.index(key) for key in ((face,0,0),(face,0,h+1),(face,h+1,h+1))]
            r={}
            for b in range(18):
                for a in range(b+1):
                    key=45*bs[a//9+b//9]+tri.index(tuple(sorted((a%9,b%9))))
                    r[key]=r.get(key,0)+v[a]*v[b]*(1 if a==b else 2)
            r=cleaner(r)
        elif kind==6:
            assert w>=0 and len(direction)==1
            from product_rows import rows as prod_rows
            forms=moment_base.rows(moment_base.TREES[data['tree']],[[0,data['j']]],ordered=True,minimize=True)
            if moment_base.ANCESTOR:forms.extend(moment_base.ancestor_forms(moment_base.TREES[data['tree']]))
            sig,f,g=data['productspecs'][index]
            r=cleaner(next(prod_rows(keys,list(map(int,name.split('_')[0][1:])),forms,[(sig,f,g,direction[0])])))
        elif kind==5:
            assert w>=0 and len(direction)==1 and index in data.get('signedblocks',[])
            from signed_wall_rows import rows as signed_rows
            r=cleaner(next(signed_rows(keys,[(index,direction[0])],list(map(int,name.split('_')[0][1:])))))
        else:
            assert name.startswith(('m','w')) and kind==4 and w>=0 and len(direction)==1 and index<9
            v=direction[0]
            ds=[0]+[h+1 for h in map(int,name.split('_')[0][1:]) if h!=index]
            n=9*len(ds)
            assert len(v)==n and all(type(t)==int for t in v)
            r={}
            for b in range(n):
                for a in range(b+1):
                    i,j=sorted((ds[a//9],ds[b//9]))
                    key=45*keys.index((index,i,j))+tri.index(tuple(sorted((a%9,b%9))))
                    r[key]=r.get(key,0)+v[a]*v[b]*(1 if a==b else 2)
            r=cleaner(r)
        for i,z in r.items():accum[i]+=w*z
    return keys,accum

def verify(data):
    keys,accum=accumulate(data)
    name=data['name']
    from residual import upper
    gap=-upper(accum,keys)
    assert gap>0
    print('checked exclusion',data['j'],name,len(data['terms']),'terms, residual gap',gap)
if __name__=='__main__':
    for f in sys.argv[1:]:verify(json.loads(gzip.decompress(Path(f).read_bytes())))
