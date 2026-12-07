"""Certificate for one common neighborhood of the Euclidean metric."""
from intervals import *
@cache
def matrixrows(A,B,C):
    a,b,c=A[:3],B[:3],C[:3]
    out=[]
    for u,v in [(0,0),(1,1),(2,2),(0,1),(0,2),(1,2)]:
        ab=a[u]*b[v];bc=b[u]*c[v]
        if u!=v:ab+=a[v]*b[u];bc+=b[v]*c[u]
        out.append((C[3]*ab-A[3]*bc,*(bc*x-ab*y for x,y in zip(a,c))))
    return tuple(out)
def robust(ij,s,t,delta):
    fixed=tuple(p for i,p in enumerate(P) if i not in ij)
    a,b=merge(ij,s),merge(ij,t)
    U=poly((*fixed,a));V=poly((*fixed,b));I=poly((*fixed,a,b))
    lo,hi,S=centralbox(U,V,I)
    def bounds(row):
        l=h=S*row[0]
        for k,v in enumerate(row[1:]):
            x,y=v*lo[k],v*hi[k]
            l+=min(x,y);h+=max(x,y)
        return l,h
    def good(rows):
        nominal=tuple(sum(c) for c in zip(*rows[:3]))
        low,_=bounds(nominal)
        sensitivity=sum(max(map(abs,bounds(q))) for q in rows)
        return low*delta.denominator>sensitivity*delta.numerator
    st=[]
    for i,p in enumerate(fixed):
        if all(good(matrixrows(p,p,q)) for q in (*fixed[:i],*fixed[i+1:],a,b)):
            st.append(i)
            if len(st)==2:return st
    for q in fixed:
        if not (good(matrixrows(a,a,q)) and good(matrixrows(b,b,q))):break
        mix=tuple(tuple(x+y for x,y in zip(r,z)) for r,z in zip(matrixrows(a,b,q),matrixrows(b,a,q)))
        if not good(mix):break
    else:st.append(12)
    return st
if __name__=='__main__':
    delta=F(sys.argv[sys.argv.index('--radius')+1]) if '--radius' in sys.argv else F(1,100)
    path=Path(__file__).with_name('affine_intervals.json' if delta==F(1,100) else f'affine_intervals_{delta.numerator}_{delta.denominator}.json')
    gen='--build' in sys.argv
    data=json.loads(path.read_text()) if path.exists() else {}
    for e in original_edges():
        k=','.join(map(str,e));fixed=tuple(p for i,p in enumerate(P) if i not in e)
        assert all(bounded((*fixed,P[i])) for i in e)
        if gen and k not in data:
            acc=[]
            def rec(s,t,n):
                faces=robust(e,s,t,delta)
                if len(faces)>=2:acc.append([s.numerator,s.denominator,t.numerator,t.denominator,*faces[:2]])
                else:
                    assert n<20,(e,s,t)
                    m=(s+t)/2
                    rec(s,m,n+1);rec(m,t,n+1)
            rec(F(0),F(1),0);data[k]=acc
            path.write_text(json.dumps(data,separators=(',',':')))
            print(k,len(acc),flush=True)
        elif not gen:
            last=F(0)
            for a,b,c,d,i,j in data[k]:
                s,t=F(a,b),F(c,d)
                assert s==last<t<=1 and robust(e,s,t,delta)==[i,j]
                last=t
            assert last==1
        poly.cache_clear();triple.cache_clear();matrixrows.cache_clear()
    assert len(data)==36
    print('All 36 edge segments excluded for all metrics with |M_ij-I_ij| <=',delta,'using',sum(map(len,data.values())),'intervals.')
