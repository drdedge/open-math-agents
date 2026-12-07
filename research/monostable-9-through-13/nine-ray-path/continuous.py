"""Check all real tangent parameters for each ray via an exact quadratic minimum."""
from rules import *
from check import evaluate
def audit(data):
    from basis import model
    keys,*_=model(data['j'],data['name'])
    K={t:k for k,t in enumerate(keys)}
    x=data['numerators']
    def value(k,a,b,row):
        z=K.get((k,a,b))
        return sum(v*x[45*z+i] for i,v in row.items()) if z is not None else 0
    ratios=[]
    for ray,p in [(vector(0),0),({0:-1},data['j']),*((vector(i),i-1) for i in range(1,9))]:
        d=dot(ray,vector(p))
        for h in map(int,data['name'].split('_')[0][1:]):
            if h==p:continue
            v=dot(ray,vector(h))
            H=value(p,0,0,d);sd=value(p,0,h+1,d);qd=value(p,h+1,h+1,d)
            for comp in (False,True):
                point=add((3,d),(1,v)) if comp else add((1,d),(-1,v))
                E=value(p,0,0,point);sm=value(p,0,h+1,point)
                M=4*H-sd if comp else sd;Q=16*H-8*sd+qd if comp else qd
                EM=4*E-sm if comp else sm
                assert H>0
                ratios.append(((8*Q+2*EM)*H-E*E-9*M*M,H*H))
    return ratios
if __name__=='__main__':
    from check import *
    from fractions import Fraction
    for f in sys.argv[1:]:
        data=json.loads(gzip.decompress(Path(f).read_bytes()))
        l=audit(data)
        print(f,sum(v<0 for v,w in l),len(l),float(min(Fraction(v,w) for v,w in l)))
