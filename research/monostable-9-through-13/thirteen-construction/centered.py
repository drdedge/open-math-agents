"""Jointly impose the centroid and inherited blocking inequalities in scaled coordinates."""
from search import *
import sys
def centroid(q):
    h=ConvexHull(q)
    if h.equations[:,-1].max()>=0 or len(h.vertices)!=len(q):raise ValueError()
    v=-h.equations[:,:3]/h.equations[:,3:]
    t=v[ConvexHull(v).simplices];w=abs(np.linalg.det(t))
    return w@t.sum(1)/(4*w.sum())
def jaccenter(x):
    q=x[:-1].reshape(-1,3)
    try:
        h=ConvexHull(q)
        if h.equations[:,-1].max()>=0 or len(h.vertices)!=len(q):raise ValueError()
        v=-h.equations[:,:3]/h.equations[:,3:]
        t=v[ConvexHull(v).simplices]
        w=abs(np.linalg.det(t))
        c=w@t.sum(1)/(4*w.sum())
        # Surface displacement under a plane-normal variation, integrated on triangles.
        z=t.sum(1)
        face=np.argmax(z@q.T,axis=1)
        area=np.linalg.norm(np.cross(t[:,1]-t[:,0],t[:,2]-t[:,0]),axis=1)/2
        second=(z[:,:,None]*z[:,None,:]+t.transpose(0,2,1)@t)/12
        dc=np.zeros((len(q),3,3))
        np.add.at(dc,face,-(second-c[None,:,None]*z[:,None,:]/3)*(
            area/(np.linalg.norm(q[face],axis=1)*w.sum()/6))[:,None,None])
        return np.c_[dc.transpose(1,0,2).reshape(3,-1),np.zeros(3)]
    except (ValueError,QhullError):
        return np.zeros((3,len(x)))
def solve(d):
    ids=np.delete(np.arange(14),d); base=N[ids]; eps=.06
    scale=np.array([eps,1,1]);q=base/(base*base).sum(1)[:,None]/scale
    c=centroid(q);q/= (1-q@c)[:,None]
    parent=score(N,True).argmax(1); child=np.where(ids!=10)[0]
    pa=np.array([list(ids).index(parent[d] if parent[i]==d else parent[i]) for i in ids[child]])
    root=list(ids).index(10)
    path=Path(__file__).parent/f'cent{d}.json'
    if path.exists():
        j=json.loads(path.read_text());q=np.array(j['q'])
    def matrix(x):
        a=x[:-1].reshape(-1,3)*scale
        return (a@a.T)/(a*a).sum(1)[:,None]-1
    def gaps(x):
        g=matrix(x);return np.r_[g[child,pa], -np.delete(g[root],root)]
    def eq(x):
        try:return centroid(x[:-1].reshape(-1,3))
        except (ValueError,QhullError):return np.ones(3)*10.
    x=np.r_[q.ravel(),0.];x[-1]=min(gaps(x))
    best=-10
    def save(x):
        nonlocal best
        try:
            a=x[:-1].reshape(-1,3)*scale;p=a/(a*a).sum(1)[:,None];g=score(p,True)
            m=min(min(g[child,pa]),-g[root].max())
            if m>best:
                best=m;path.write_text(json.dumps(dict(drop=d,margin=m,q=(a/scale).tolist(),planes=p.tolist())))
        except (ValueError,QhullError):pass
    save(x)
    for b in (.002,.0001,.000005):
        old=x[:-1].copy()
        res=minimize(lambda y:-y[-1]+b*np.sum((y[:-1]-old)**2),x,method='SLSQP',constraints=[dict(type='ineq',fun=lambda y:gaps(y)-y[-1]),dict(type='eq',fun=eq,jac=jaccenter)],bounds=[(-8,8)]*39+[(-1,.001)],callback=save,options=dict(maxiter=160,ftol=1e-11))
        print(d,b,best,res.message,flush=True);x=res.x
        if best>1e-7:break
if __name__=='__main__':
    for d in map(int,sys.argv[1:]):solve(d)
