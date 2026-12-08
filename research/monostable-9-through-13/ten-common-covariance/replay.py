from fractions import Fraction as F
from pathlib import Path
import json,itertools
A=[(0,0,3),(0,0,-3),*((x,y,z) for z in (1,-1) for x,y in [(1,0),(0,1),(-1,-1)]),(1,-1,0),(-1,1,0)]
h=[F(i,100) for i in (1,1,9,9,9,9,9,9,22,22)]
Q=[list(map(F,row)) for row in json.loads(Path(__file__).with_name('flow.json').read_text())]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
assert sum(h)==1 and all(0<s<=F(1,4) for s in h)
assert all(dot(h,a)==0 for a in zip(*A))
for i in range(10):
 assert any(all(j==i or dot(w,A[i])>dot(w,A[j]) for j in range(10)) for w in itertools.product(range(-6,7),repeat=3))
 assert Q[i][i]==0 and sum(Q[i])==sum(row[i] for row in Q)==h[i]
 for j in range(10):
    assert 0<=Q[i][j]<=min(h[i]*F(10,27),4*h[i]*h[j])
 for k in range(3):
    assert 3*dot(Q[i],[a[k] for a in A])==-A[i][k]*h[i]
variance=sum(s*a[2]**2 for s,a in zip(h,A))
assert variance==F(18,25) and A[0][2]**2>9*variance
print('10 exposed normals, exact stationary common masses, all ten capped source rows verified.')
print('Squared axial projection 9 exceeds the physical bound',9*variance)
