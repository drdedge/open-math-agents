"""Search and replay exact branch proofs for rationally relaxed blocker rows."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from interval import *
import certify
from certify import Search,impossible
# The discovery helper writes unresolved relaxed LPs beside its module.
# Redirect the optional diagnostic to this experiment.
certify.__file__=__file__
from affine import primitive
import json,lzma
def make(edge,s,t):
    pts,adj=boxes(edge,s,t)
    G=1<<35
    def relax(row):
        mid=[int((u+v)*G/2) for u,v in row]
        uncertainty=sum(max(abs(G*u-m),abs(G*v-m)) for (u,v),m in zip(row,mid))
        err=uncertainty.__ceil__()
        assert err>uncertainty
        return primitive([v+err if i<3 else v for i,v in enumerate(mid)])
    obj=object.__new__(Search)
    obj.ids=list(range(13));obj.faces=[];obj.rows={};obj.dirs=[]
    obj.approx={};obj.nodes=0;obj.cache=[];obj.witness=None
    sq=[irow(p,p) for p in pts]
    for i,nb in enumerate(adj):
        face=[]
        for j in sorted(nb):
            k=f'{i}-{j}'
            face.append('b'+k)
            obj.rows['b'+k]=relax(irow(pts[i],[minus(y,x) for x,y in zip(pts[i],pts[j])]))
            obj.rows['o'+k]=relax([minus(y,x) for x,y in zip(sq[i],sq[j])])
        obj.faces.append(face)
    for d in product(range(-1,2),repeat=3):
        if d>(0,0,0):
            k='d'+','.join(map(str,d))
            obj.dirs.append(k);obj.rows[k]=primitive(bil(d,d))
    return obj
def path_for(edge,s,t):
    return Path(__file__).with_name(f'edge-{edge[0]}-{edge[1]}-{s.numerator}-{s.denominator}-{t.numerator}-{t.denominator}.xz')
def verify(obj,root,tree,cache):
    def visit(node,used):
        if isinstance(node,list):
            sig=tuple(sorted(node))
            rr=[]
            for k in sig:
                if k.startswith('d'):
                    d=tuple(map(int,k[1:].split(',')));assert len(d)==3 and any(d)
                    if k not in obj.rows:obj.rows[k]=primitive(bil(d,d))
                    rr.append(obj.rows[k])
                else:
                    assert k[0] in 'bo' and 'b'+k[1:] in used
                    rr.append(obj.rows[k])
            if sig not in cache:
                assert impossible(rr);cache.add(sig)
        elif 'cycle' in node:
            c=node['cycle']
            assert len(set(c))==len(c)>=2 and all(f'b{i}-{j}' in used for i,j in zip(c,c[1:]+c[:1]))
        else:
            i=node['face'];assert 0<=i<13 and i!=root
            assert len(node['children'])==len(obj.faces[i])
            for k,ch in zip(obj.faces[i],node['children']):visit(ch,used|{k})
    visit(tree,set())
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    i,j,n,m,k=map(int,sys.argv[1:6])
    edge=(i,j);s,t=F(n,k),F(m,k)
    obj=make(edge,s,t);path=path_for(edge,s,t)
    roots=json.loads(lzma.decompress(path.read_bytes())) if path.exists() else {}
    cache=set()
    if '--build' in sys.argv:
        for r in range(13):
            if str(r) in roots:continue
            tree=obj.prove([],set(range(13))-{r})
            verify(obj,r,tree,cache)
            roots[str(r)]=tree
            tmp=path.with_suffix('.tmp');tmp.write_bytes(lzma.compress(json.dumps(roots,separators=(',',':')).encode()));tmp.replace(path)
            print(r,obj.nodes,len(cache),flush=True)
    for r,tree in roots.items():verify(obj,int(r),tree,cache)
    assert set(map(int,roots))==set(range(13))
    print(edge,s,t,'all thirteen roots excluded, circuits',len(cache))
