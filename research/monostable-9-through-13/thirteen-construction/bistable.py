"""Find a well-separated two-stable-face diagnostic from a near-tie."""
from search import *
p=np.array(json.loads((Path(__file__).parent/'drop5-stable9.json').read_text())['planes'])
stable=score(p)<0
def cons(x):
    try:return np.where(stable,-1,1)*score(p+x[:-1].reshape(-1,3))-x[-1]
    except (ValueError,QhullError):return np.full(13,-1.)
x=np.zeros(40)
r=minimize(lambda y:-y[-1]+.001*np.dot(y[:-1],y[:-1]),x,method='SLSQP',constraints=[dict(type='ineq',fun=cons)],bounds=[(-.1,.1)]*39+[(-1,.001)],options=dict(maxiter=100,ftol=1e-11))
q=p+r.x[:-1].reshape(-1,3)
g=score(q)
print(np.where(g<0),np.abs(g).min())
(Path(__file__).parent/'bistable.json').write_text(json.dumps(dict(planes=q.tolist(),gaps=g.tolist())))
