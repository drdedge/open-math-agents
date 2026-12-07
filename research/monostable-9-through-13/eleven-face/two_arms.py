"""Two five-by-five certificates for the universal two-arm theorem."""
from itertools import permutations

def determinant(B):
    n=len(B)
    s=0
    for p in permutations(range(n)):
        t=(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))
        for i,k in enumerate(p):t*=B[i][k]
        s+=t
    return s

def check(par,weights,expect):
    B=[[0]*5 for _ in range(5)]
    def sym(i,j,v):
        B[i][j]+=v
        B[j][i]+=v
    for i,(p,c) in enumerate(zip(par,weights),1):
        sym(i,i,c)
        sym(i,p,-c)
    for i,c in [(0,3),(1,1)]:
        sym(i,0,c)
        sym(i,4,3*c)
    minors=[determinant([r[:i] for r in B[:i]]) for i in range(1,6)]
    assert minors==expect and min(minors)>0
    print(minors)
if __name__=='__main__':
    check([0,0,2,3],[1,6,10,18],[6,12,72,240,432])
    check([0,1,2,3],[5,8,13,20],[6,44,320,884,24])
