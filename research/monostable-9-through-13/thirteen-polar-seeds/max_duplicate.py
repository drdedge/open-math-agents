from duplicate import *
def verify(key,mult,w,mask=None):
    n,rs=model(key,[mult]*10,list(range(10)));a=[F(0)]*n;b=F(0)
    for i,z in w:
        assert type(i)==int and 0<=i<len(rs) and type(z)==int and z>0
        q,t=rs[i]
        for j,c in q.items():a[j]+=z*c
        b+=z*t
    gap=b-sum(max(x,0) for x in a)
    assert gap>0;return float(gap/sum(v for _,v in w))
def solve(key,m):
    import numpy as np
    from scipy.optimize import linprog
    n,rs=model(key,[m]*10,list(range(10)));A=np.zeros((len(rs),n+1));b=[]
    for j,(d,t) in enumerate(rs):
        for i,c in d.items():A[j,i]=-c
        A[j,-1]=-1;b.append(-t)
    sol=linprog([0]*n+[1],A_ub=A,b_ub=b,bounds=[(None,None)]*n+[(0,None)],method='highs');assert sol.success
    if sol.fun>1e-7:
        w=[(i,round(-z*10**10)) for i,z in enumerate(sol.ineqlin.marginals) if round(-z*10**10)>0];verify(key,m,w);return w
def main():
    if not __debug__:raise RuntimeError('Use Python without -O.')
    for f in sorted((P/'caps').glob('[0-9]*.json')):
        key=f.stem;dst=P/'caps'/f'full-{key}.json'
        if 'search' in sys.argv:
            for m in (100,2):
                w=solve(key,m)
                if w:dst.write_text(json.dumps([m,w]));break
        if dst.exists():
            m,w=json.loads(dst.read_text());print(key,m,len(w),verify(key,m,w),flush=True)
if __name__=='__main__':main()
