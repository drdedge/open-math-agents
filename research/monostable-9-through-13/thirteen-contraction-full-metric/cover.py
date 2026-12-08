"""Continue interior certificates onto adjacent dyadic subintervals."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from branches import *
from functools import cache
DIR=Path(__file__).resolve().parent
edge=(1,3)
def filename(a,b):
    return DIR/f'cover-{a.numerator}-{a.denominator}-{b.numerator}-{b.denominator}.xz'
def cover(a,b,seed):
    path=filename(a,b)
    obj=make(edge,a,b)
    @cache
    def good(ks):
        rr=[]
        for k in ks:
            if k.startswith('d') and k not in obj.rows:
                de=tuple(map(int,k[1:].split(',')))
                obj.rows[k]=primitive(bil(de,de))
            rr.append(obj.rows[k])
        return impossible(rr)
    def repair(node,used,remaining,oldfaces):
        if isinstance(node,list):
            if good(tuple(node)):return node
        elif 'cycle' in node:return node
        else:
            i=node['face']
            old=dict(zip(oldfaces[i],node['children']))
            kids=[]
            for k in obj.faces[i]:
                cur=used+[k];rem=remaining-{i}
                kids.append(repair(old[k],cur,rem,oldfaces) if k in old else obj.prove(cur,rem))
            return dict(face=i,children=kids)
        return obj.prove(used,remaining)
    trees,oldfaces=seed
    out=json.loads(lzma.decompress(path.read_bytes())) if path.exists() else {}
    seen=set()
    for r in sorted(range(13),key=lambda i:(i!=1,i)):
        if str(r) not in out:
            try:tree=repair(trees[str(r)],[],set(range(13))-{r},oldfaces)
            except RuntimeError:return None
            verify(obj,r,tree,seen);out[str(r)]=tree
            tmp=path.with_suffix('.tmp')
            tmp.write_bytes(lzma.compress(json.dumps(out,separators=(',',':')).encode()));tmp.replace(path)
        else:verify(obj,r,out[str(r)],seen)
    print(a,b,'verified',len(seen),'circuits',obj.nodes,'repair search nodes',flush=True)
    return out,obj.faces
def replay():
    bounds=[]
    for path in DIR.glob('cover-*.xz'):
        m,n,p,q=map(int,path.stem.split('-')[1:])
        a,b=F(m,n),F(p,q)
        data=json.loads(lzma.decompress(path.read_bytes()))
        if len(data)!=13:continue
        obj=make(edge,a,b);cache=set()
        assert set(map(int,data))==set(range(13))
        for r,node in data.items():verify(obj,int(r),node,cache)
        bounds.append((a,b))
    merged=[]
    for a,b in sorted(bounds):
        if merged and merged[-1][1]>=a:merged[-1]=(merged[-1][0],max(merged[-1][1],b))
        else:merged.append((a,b))
    print('Verified coverage:',[(str(a),str(b)) for a,b in merged],flush=True)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    if '--build' not in sys.argv:replay();sys.exit()
    center=F(1,2)
    small=F(1,1024)
    ref=path_for(edge,center-small,center+small)
    seed=json.loads(lzma.decompress(ref.read_bytes())),make(edge,center-small,center+small).faces
    assert len(seed[0])==13
    sign=int(sys.argv[1]);pos=center
    step=F(1,32)
    end=F(sys.argv[sys.argv.index('--end')+1]) if '--end' in sys.argv else F(sign>0)
    assert 0<=end<=1 and (end-pos)*sign>0
    while pos!=end:
        step=min(step,abs(end-pos))
        a,b=sorted((pos,pos+sign*step))
        attempt=cover(a,b,seed)
        if not attempt:
            print('subdividing',a,b,flush=True)
            step/=2
            if step<F(1,1024):break
            continue
        pos+=sign*step;seed=attempt
