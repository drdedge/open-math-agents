"""Enumerate bottom four projections, pruning prefixes with an integer Gram dual."""
from pathlib import Path
import gzip,json,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ten-centroid'))
from verify_cap import forms, definite, pairs, sym, unit
from functools import cache
N=10
@cache
def base(tree):
    if sys.argv[0].endswith("georank.py"):
        from geometry import geometry
        return forms(tree,-1)+geometry(tree)
    return forms(tree,-1)
def rows(tree,dirs):
    fs=base(tree).copy()
    for w,order in dirs:
        if not order:continue
        f=[sym(dict(enumerate(w)),u) for u in unit]
        for t,i in enumerate(order):
            for j in range(N):
                if j not in order[:t+1]:
                    fs.append([a-b for a,b in zip(f[j],f[i])])
        for h in range(N):
            low=[i for i in order if i!=h]
            low=(low+[order[-1]]*3)[:3]
            if not low:continue
            fs.append([-9*a-10*b-10*c-7*d for a,b,c,d in zip(f[h],*(f[p]for p in low))])
    return fs
def verify(fs,dual):
    assert all(type(i)==type(v)==int and 0<=i<len(fs) and v>0 for i,v in dual)
    return definite([-sum(v*fs[i][j] for i,v in dual) for j in range(len(pairs))])
def test(fs):
    import clarabel,numpy as np
    from scipy.sparse import csc_matrix
    n=len(pairs);m=len(fs);A=np.zeros((1+m+n,n+1));b=np.zeros(len(A));b[0]=1
    mult=np.array([1 if i==j else 2 for i,j in pairs])
    A[0,:n]=2-mult
    F=np.asarray(fs);norm=np.maximum(1,np.max(abs(F),axis=1))
    A[1:1+m,:n]=-F*mult/norm[:,None];A[1:1+m,n]=-1
    A[1+m:,:n]=-np.diag(np.sqrt(mult))
    s=clarabel.DefaultSettings();s.verbose=False;s.max_threads=1
    z=clarabel.DefaultSolver(csc_matrix((n+1,n+1)),np.r_[np.zeros(n),1],csc_matrix(A),b,[clarabel.ZeroConeT(1),clarabel.NonnegativeConeT(m),clarabel.PSDTriangleConeT(N)],s).solve()
    if z.x[-1]<1e-9:return
    for scale in (10**5,10**8,10**11):
        dual=[(i,round(scale*y/d))for i,(y,d) in enumerate(zip(z.z[1:1+m],norm)) if y>1e-7 and round(scale*y/d)>0]
        if verify(fs,dual):return dual
def run(ix,ws,check):
    p=Path(f'{Path(sys.argv[0]).stem}-{ix}-'+'_'.join(''.join(map(str,w))for w in ws)+'.gz')
    tree=tuple(json.loads((Path(__file__).resolve().parents[1]/'ten-centroid/targets.json').read_text())[str(ix)])
    data=json.loads(gzip.decompress(p.read_bytes())) if p.exists() else {}
    openleaf=[]
    def visit(dirs):
        key='/'.join(''.join(map(str,o))for w,o in dirs)
        if key in data:
            if check:assert verify(rows(tree,dirs),data[key])
            return
        if not check:
            z=test(rows(tree,dirs))
            if z:data[key]=z;return
        w,o=dirs[-1]
        if len(o)==4:
            if len(dirs)==len(ws):openleaf.append(key);return
            visit(dirs+[(ws[len(dirs)],())]);return
        for i in range(N):
            if i not in o:visit(dirs[:-1]+[(w,o+(i,))])
    # Start each direction with a least label.
    for i in range(N):visit([(ws[0],(i,))])
    if not check:p.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
    print(ix,len(data),'certificates;',len(openleaf),'open leaves',openleaf[:12],flush=True)
if __name__=='__main__':run(int(sys.argv[1]),[tuple(map(int,s)) for s in sys.argv[2].split(',')],sys.argv[3:] == ['check'])
