"""Check an exact feasible lifted SDP point using only standard Python."""
import gzip,json,sys
from pathlib import Path
from basis import model,tri
def evaluate(row,x):return sum(v*x[k] for k,v in row.items())
def definite(a):
    last=1
    n=len(a)
    for k in range(n):
        p=a[k][k]
        if p<=0:return False
        for i in range(k+1,n):
            for j in range(i,n):
                v,r=divmod(p*a[i][j]-a[i][k]*a[k][j],last)
                assert r==0
                a[i][j]=a[j][i]=v
        last=p
    return True
def check(data):
    import moment_base
    moment_base.TREE=data['tree']
    moment_base.EXTRA=data.get('extra',[])
    moment_base.CUT4=data.get('cut4',[])
    moment_base.MORE=data.get('more',False)
    moment_base.PAIR=data.get('pair',False)
    moment_base.ORDER=data.get('order',[])
    if moment_base.MORE:
        from ray205_check import check as check_rays
        check_rays()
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
    if data.get('local'):
        for h in map(int,data['name'].split('_')[0][1:]):
            for k in range(9):
                if k==h:continue
                blocks=[keys.index(key) for key in ((k,0,0),(k,0,h+1),(k,h+1,h+1))]
                a=[[x[45*blocks[i//9+j//9]+tri.index(tuple(sorted((i%9,j%9))))] for j in range(18)] for i in range(18)]
                assert definite(a)
    if data['name'].startswith(('m','w')) and data.get('local'):
        for face in range(9):
            ds=[0]+[h+1 for h in map(int,data['name'].split('_')[0][1:]) if h!=face]
            n=9*len(ds)
            a=[]
            for r in range(n):
                row=[]
                for c in range(n):
                    i,j=sorted((ds[r//9],ds[c//9]))
                    row.append(x[45*keys.index((face,i,j))+tri.index(tuple(sorted((r%9,c%9))))])
                a.append(row)
            assert definite(a)
    print('checked',data['j'],data['name'],len(x),'variables',len(eq),'equalities',len(rs),'inequalities',len(pos),'positive definite blocks')
if __name__=='__main__':
    check(json.loads(gzip.decompress(Path(sys.argv[1]).read_bytes())))
