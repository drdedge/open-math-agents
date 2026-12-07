"""Check an exact feasible lifted SDP point using only standard Python."""
import gzip,json,sys
from pathlib import Path
from basis import model,tri
def evaluate(row,x):return sum(v*x[k] for k,v in row.items())
def definite(a):
    last=1
    for k in range(9):
        p=a[k][k]
        if p<=0:return False
        for i in range(k+1,9):
            for j in range(i,9):
                v,r=divmod(p*a[i][j]-a[i][k]*a[k][j],last)
                assert r==0
                a[i][j]=a[j][i]=v
        last=p
    return True
def check(data):
    keys,eq,rs,pos=model(data['j'],data['name'])
    x=data['numerators'];den=data['denominator']
    assert len(x)==len(keys)*45 and all(type(n)==int for n in x)
    assert x[0]==den and den>0
    assert all(evaluate(r,x)==0 for r in eq)
    assert all(evaluate(r,x)>=0 for r in rs)
    for h in pos:
        a=[[0]*9 for _ in range(9)]
        for z,(i,j) in enumerate(tri):
            a[i][j]=a[j][i]=sum(w*x[45*k+z] for k,w in h.items())
        assert definite(a)
    print('checked',data['j'],data['name'],len(x),'variables',len(eq),'equalities',len(rs),'inequalities',len(pos),'positive definite blocks')
if __name__=='__main__':
    check(json.loads(gzip.decompress(Path(sys.argv[1]).read_bytes())))
