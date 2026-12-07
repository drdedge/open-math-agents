"""Test affine images of intersections of Reshetov's Appendix A support planes."""
import argparse
import ctypes
import ctypes.util
import itertools
import json
import math
from fractions import Fraction as F
from functools import reduce

NORMALS = [(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),
           (1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),
           (0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
def dot(x,y): return sum(a*b for a,b in zip(x,y))
def cross(a,b): return (a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
def det(a,b,c): return dot(a,cross(b,c))
def geom(ids, normals=NORMALS, offsets=None):
    ns = [normals[i] for i in ids]
    bs = [dot(n,n) for n in ns] if offsets is None else [offsets[i] for i in ids]
    # An unbounded full-dimensional intersection has an extreme recession ray
    # crossing two independent input planes (the normals span 3-space here).
    assert any(det(*t) for t in itertools.combinations(ns,3))
    for n,m in itertools.combinations(ns,2):
        d=cross(n,m)
        if any(d):
            signs=[dot(k,d) for k in ns]
            if min(signs)>=0 or max(signs)<=0: return None
    verts={}
    for i,j,k in itertools.combinations(range(len(ns)),3):
        a,b,c=ns[i],ns[j],ns[k]
        den=det(a,b,c)
        if den==0: continue
        num=tuple(sum(h*t for h,t in zip((bs[i],bs[j],bs[k]),col)) for col in zip(cross(b,c),cross(c,a),cross(a,b)))
        if den<0: den=-den; num=tuple(-x for x in num)
        sl=[den*h-dot(num,n) for h,n in zip(bs,ns)]
        if min(sl)>=0: verts[tuple(F(s,den) for s in num)]={l for l,t in enumerate(sl) if t==0}
    mass=0
    m=[0,0,0]
    adj=[set() for n in ns]
    for i in range(len(ns)):
        vs=[v for v,ac in verts.items() if i in ac]
        assert len(vs)>=3
        mid=tuple(sum(col)/len(vs) for col in zip(*vs))
        edge_count=0
        for v,w in itertools.combinations(vs,2):
            js=(verts[v]&verts[w])-{i}
            if not js: continue
            assert len(js)==1
            adj[i].update(js)
            edge_count+=1
            vol=abs(det(v,w,mid))
            assert vol>0
            mass+=vol
            for q in range(3): m[q]+=vol*(v[q]+w[q]+mid[q])
        assert edge_count==len(vs)
    cs=[x/(4*mass) for x in m]
    hs=[b-dot(n,cs) for b,n in zip(bs,ns)]
    assert min(hs)>0
    return ns,hs,adj
def bil(a,b):
    return [a[0]*b[0],a[1]*b[1],a[2]*b[2],a[1]*b[2]+a[2]*b[1],a[0]*b[2]+a[2]*b[0],a[0]*b[1]+a[1]*b[0]]
def primitive(row):
    den=math.lcm(*(F(x).denominator for x in row))
    nums=[int(x*den) for x in row]
    g=reduce(math.gcd,nums,0)
    return [n//g for n in nums] if g else nums
def strict(row):
    def term(c,k):
        return f'(* {c} q{k})' if c>=0 else f'(- (* {-c} q{k}))'
    return '(> (+ '+' '.join(term(x,k) for k,x in enumerate(primitive(row)) if x)+' 0) 0)'
def model(ids,extra=(),full=False):
    ge=geom(ids)
    if ge is None: return None
    ns,hs,adj=ge
    forms=[]
    for i,n in enumerate(ns):
        forms.append([strict(bil(n,[hs[i]*v-hs[j]*u for u,v in zip(n,ns[j])])) for j in sorted(adj[i])])
    # A monostable body permits at most one face with no strict blocker.
    lines=['(set-logic '+('QF_NRA' if full else 'QF_LRA')+')']+[f'(declare-const q{k} Real)' for k in range(6)]
    lines+=['(assert (= (+ q0 q1 q2) 1))']
    dirs=list(itertools.product(range(-1,2),repeat=3))
    for v in sorted(set([*extra,*dirs])):
        if any(v): lines.append('(assert '+strict(bil(v,v))+')')
    for i,rows in enumerate(forms): lines.append(f'(define-fun b{i} () Bool (or '+' '.join(rows)+'))')
    for i,j in itertools.combinations(range(len(ns)),2): lines.append(f'(assert (or b{i} b{j}))')
    if full:
        lines+=['(assert (> (- (* q0 q1) (* q5 q5)) 0))','(assert (> (+ (* q0 q1 q2) (* 2 q3 q4 q5) (- (* q0 q3 q3)) (- (* q1 q4 q4)) (- (* q2 q5 q5))) 0))']
    return '\n'.join(lines)
def solve(s,ms):
    z=ctypes.CDLL(ctypes.util.find_library('z3'))
    p=ctypes.c_void_p; c=ctypes.c_char_p
    def fn(name,arg,ret):
        f=getattr(z,'Z3_'+name); f.argtypes=arg; f.restype=ret;return f
    cfg=fn('mk_config',[],p)()
    ctx=fn('mk_context',[p],p)(cfg)
    fn('del_config',[p],None)(cfg)
    run=fn('eval_smtlib2_string',[p,c],c)
    answer=run(ctx,(f'(set-option :timeout {ms})\n'+s+'\n(check-sat)').encode()).decode().strip()
    values=run(ctx,b'(get-value (q0 q1 q2 q3 q4 q5))').decode() if answer=='sat' else ''
    fn('del_context',[p],None)(ctx)
    return answer,values
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('deleted',type=int,nargs='*')
    ap.add_argument('--time',type=int,default=10000)
    ap.add_argument('--full',action='store_true')
    a=ap.parse_args()
    smt=model([i for i in range(14) if i not in a.deleted],full=a.full)
    print(solve(smt,a.time) if smt else 'unbounded',flush=True)
