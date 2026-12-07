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
@cache
def graph(ij,s,t,weight):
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
        nominal=tuple(weight[0]*x+weight[1]*y+weight[2]*z for x,y,z in zip(*rows[:3]))
        return bounds(nominal)[0]>0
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
    return tuple(frozenset(v) for v in successors)

@cache
def robust(ij,s,t,span):
    gs=[(fast_graph if fast else graph)(ij,s,t,w) for w in span]
    successors=[set().union(*row) for row in zip(*gs)]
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
@cache
def known_geometry(edge,s,t):
    fixed=tuple(p for i,p in enumerate(P) if i not in edge)
    a,b=merge(edge,s),merge(edge,t)
    return fixed,a,b,centralbox(poly((*fixed,a)),poly((*fixed,b)),poly((*fixed,a,b)))
@cache
def ordered_forms(edge,s,t,i,j):
    fixed,a,b,box=known_geometry(edge,s,t)
    if i==12:
        q=fixed[j]
        mixed=tuple(tuple(x+y for x,y in zip(r,z))for r,z in zip(matrixrows(a,b,q),matrixrows(b,a,q)))
        return (matrixrows(a,a,q),matrixrows(b,b,q),mixed)
    p=fixed[i]
    qs=(a,b) if j==12 else (fixed[j],)
    return tuple(matrixrows(p,p,q) for q in qs)
@cache
def strictly_excludes(edge,s,t,weight,i,j):
    lo,hi,scale=known_geometry(edge,s,t)[-1]
    for forms in ordered_forms(edge,s,t,i,j):
        v=[weight[0]*x+weight[1]*y+weight[2]*z for x,y,z in zip(*forms[:3])]
        if v[0]*scale+sum(k*(l if k>=0 else h) for k,l,h in zip(v[1:],lo,hi))<=0:return False
    return True
def bisect_tri(tri,i):
    a,b,c=tri[i],tri[(i+1)%3],tri[(i+2)%3]
    sa,sb=sum(a),sum(b)
    v=tuple(sb*x+sa*y for x,y in zip(a,b));g=gcd(*v);v=tuple(x//g for x in v)
    return (a,v,c),(v,b,c)
def longest(tri):
    def dist(i):
        a,b=tri[i],tri[(i+1)%3]
        return sum((F(x,sum(a))-F(y,sum(b)))**2 for x,y in zip(a,b))
    return max(range(3),key=dist)
if __name__=='__main__':
    path=Path(__file__).with_name('diagonal.json')
    gen='--build' in sys.argv
    fast='--fast' in sys.argv
    if fast:from diagonal_fast import fast_graph,table
    data=json.loads(path.read_text()) if path.exists() else {}
    base=((1,0,0),(0,1,0),(0,0,1))
    for e in original_edges():
        k=','.join(map(str,e));fixed=tuple(p for i,p in enumerate(P) if i not in e)
        assert all(bounded((*fixed,P[i])) for i in e)
        if gen and k not in data:
            nodes=[0]
            def cover(s,t,tri,n):
                nodes[0]+=1
                ff=robust(e,s,t,tri)
                if len(ff)>=2:return ff[:2]
                assert n<60 and nodes[0]<100000,(e,s,t,tri,n)
                if (n<15 or n%5!=0) and all(robust(e,s,t,(p,)) for p in tri):
                    i=longest(tri);l,r=bisect_tri(tri,i)
                    return [i,cover(s,t,l,n+1),cover(s,t,r,n+1)]
                m=(s+t)/2
                return ['t',cover(s,m,tri,n+1),cover(m,t,tri,n+1)]
            try:node=cover(F(0),F(1),base,0)
            except AssertionError as err:
                print('open',e,err,flush=True)
                continue
            data[k]=node
            temp=path.with_suffix('.tmp');temp.write_text(json.dumps(data,separators=(',',':')));temp.replace(path)
            print(k,nodes[0],flush=True)
        elif not gen:
            def visit(node,s,t,tri):
                if len(node)==2:
                    left,right=map(set,node)
                    assert left and right and left.isdisjoint(right) and max(left|right)<13 and min(left|right)>=0
                    for q in tri:
                        for part in (left,right):
                            assert all(strictly_excludes(e,s,t,q,i,j) for i in part for j in range(13) if j not in part)
                    return 1
                assert len(node)==3
                if node[0]=='t':
                    m=(s+t)/2
                    return visit(node[1],s,m,tri)+visit(node[2],m,t,tri)
                i=node[0];assert type(i)is int and 0<=i<3
                l,r=bisect_tri(tri,i)
                return visit(node[1],s,t,l)+visit(node[2],s,t,r)
            if k in data:print(k,visit(data[k],F(0),F(1),base),flush=True)
        poly.cache_clear();triple.cache_clear();matrixrows.cache_clear();robust.cache_clear();graph.cache_clear();strictly_excludes.cache_clear();ordered_forms.cache_clear();known_geometry.cache_clear()
        if fast:fast_graph.cache_clear();table.cache_clear()
    assert set(data)=={','.join(map(str,e)) for e in original_edges()}
    print('Certified entire positive diagonal metric cone for',len(data),'of 36 full contraction segments.')
