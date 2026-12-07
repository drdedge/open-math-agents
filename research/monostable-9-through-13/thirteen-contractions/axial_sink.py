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
def robust(ij,s,t,span):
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
        for weight in span:
            nominal=tuple(weight.numerator*x+(weight.denominator-weight.numerator)*(y+z) for x,y,z in zip(*rows[:3]))
            if bounds(nominal)[0]<=0:return False
        return True
    successors=[]
    for i,p in enumerate(fixed):
        ns={j for j,q in enumerate(fixed) if j!=i and not good(matrixrows(p,p,q))}
        if not all(good(matrixrows(p,p,u)) for u in (a,b)):ns.add(12)
        successors.append(ns)
    ns=set()
    for j,q in enumerate(fixed):
        if not (good(matrixrows(a,a,q)) and good(matrixrows(b,b,q))):ns.add(j);continue
        mix=tuple(tuple(x+y for x,y in zip(r,z)) for r,z in zip(matrixrows(a,b,q),matrixrows(b,a,q)))
        if not good(mix):ns.add(j)
    successors.append(ns)
    closed=[]
    for i in range(13):
        used={i};pending=[i]
        while pending:
            v=pending.pop()
            fresh=successors[v]-used
            used.update(fresh);pending.extend(fresh)
        closed.append(sorted(used))
    closed.sort(key=lambda g:(len(g),g))
    for a in closed:
        for b in closed:
            if set(a).isdisjoint(b):return [a,b]
    return []
if __name__=='__main__':
    path=Path(__file__).with_name('axial_sink.json')
    gen='--build' in sys.argv
    points=[F(0),*[m/(1+m)for m in [F(1,1000),F(1,100),F(1,10),F(1),F(10),F(100),F(1000)]],F(1)]
    data=json.loads(path.read_text()) if path.exists() else {}
    for e in original_edges():
        k=','.join(map(str,e));fixed=tuple(p for i,p in enumerate(P) if i not in e)
        assert all(bounded((*fixed,P[i])) for i in e)
        if gen and k not in data:
            acc=[]
            def rectangle(s,t,lo,hi,n):
                ff=robust(e,s,t,[lo,hi])
                if len(ff)>=2:return ff[:2]
                assert n<28,(e,s,t,lo,hi)
                m=(s+t)/2;v=(lo+hi)/2
                # Split the metric axis only when it actually changes the result.
                if len(robust(e,s,t,[lo,lo]))>=2 and len(robust(e,s,t,[hi,hi]))>=2:
                    return ['m',rectangle(s,t,lo,v,n+1),rectangle(s,t,v,hi,n+1)]
                return ['t',rectangle(s,m,lo,hi,n+1),rectangle(m,t,lo,hi,n+1)]
            for lo,hi in zip(points,points[1:]):acc.append(rectangle(F(0),F(1),lo,hi,0))
            data[k]=acc;path.write_text(json.dumps(data,separators=(',',':')))
            print(k,flush=True)
        elif not gen:
            def visit(node,s,t,lo,hi):
                if node[0]=='t':
                    m=(s+t)/2
                    return visit(node[1],s,m,lo,hi)+visit(node[2],m,t,lo,hi)
                if node[0]=='m':
                    v=(lo+hi)/2
                    return visit(node[1],s,t,lo,v)+visit(node[2],s,t,v,hi)
                assert robust(e,s,t,[lo,hi])==node and len(node)==2
                return 1
            for node,lo,hi in zip(data[k],points,points[1:],strict=False):
                visit(node,F(0),F(1),lo,hi)
            assert len(data[k])==len(points)-1
        poly.cache_clear();triple.cache_clear();matrixrows.cache_clear()
    assert len(data)==36
    print('All edges closed at all positive x-axis metric coefficients.')
