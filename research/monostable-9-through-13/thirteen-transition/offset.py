"""Exact stability on complete fixed-normal, single-support deformation intervals."""
from itertools import combinations
from fractions import Fraction as Q
from pathlib import Path
from math import comb,lcm
import argparse,json
from verify_near import dot,cross,det
RES=[(19,70,-410),(0,289,-186),(-26,-389,-2),(-6,207,-331),(13,-329,101),(1,-167,233),(-5,-263,181),(0,-73,253),(-27,-85,-443),(0,107,201),(0,181,103),(0,287,-27),(32,-394,-134),(0,18,244)]
def inv(mat):
    a=[list(row)+[Q(i==j) for j in range(len(mat))] for i,row in enumerate(mat)]
    for i in range(len(a)):
        t=next(j for j in range(i,len(a)) if a[j][i]);a[i],a[t]=a[t],a[i]
        v=a[i][i];a[i]=[q/v for q in a[i]]
        for j,row in enumerate(a):
            if j!=i:a[j]=[b-row[i]*c for b,c in zip(row,a[i])]
    return [row[len(a):] for row in a]
GRID=[Q(i,4) for i in range(5)]
B=inv([[comb(4,i)*u**i*(1-u)**(4-i) for i in range(5)] for u in GRID])
def scan(normal,moving,lo,hi,depth,reciprocal=False):
    n=len(normal);offs=[dot(v,v) for v in normal]
    varies=lambda i:(i!=moving) if reciprocal else (i==moving)
    table=[];breaks={lo,hi}
    for ids in combinations(range(n),3):
        ns=[normal[i] for i in ids];d=det(*ns)
        if not d:continue
        co=[cross(ns[1],ns[2]),cross(ns[2],ns[0]),cross(ns[0],ns[1])]
        A=tuple(Q(sum(offs[i]*c[k] for i,c in zip(ids,co) if not varies(i)),d) for k in range(3))
        T=tuple(Q(sum(offs[i]*c[k] for i,c in zip(ids,co) if varies(i)),d) for k in range(3))
        left,right=lo,hi
        for i,v in enumerate(normal):
            a=(0 if varies(i) else offs[i])-dot(v,A)
            b=(offs[i] if varies(i) else 0)-dot(v,T)
            if b>0:left=max(left,-a/b)
            elif b<0:right=min(right,-a/b)
            elif a<0:break
            if left>right:break
        else:
            if left<right:
                table.append((set(ids),A,T,left,right));breaks.update((left,right))
    breaks=sorted(breaks);stats=dict(chambers=0,subdivisions=0,unresolved=0,points=0,minimum_proved=13)
    for l,r in zip(breaks,breaks[1:]):
        mid=(l+r)/2;entries=[rec for rec in table if rec[3]<mid<rec[4]]
        # Merge identical triple vertices if a fixed non-simple vertex persists.
        merged={}
        for ids,a,b,_,_ in entries:merged.setdefault((a,b),set()).update(ids)
        pts=list(merged);inc=[merged[k] for k in pts];faces=[[i for i in range(len(pts)) if k in inc[i]] for k in range(n)]
        tris=[]
        for vs in faces:
            if len(vs)<3:continue
            apex=vs[0]
            for p,q in combinations(vs[1:],2):
                if len(inc[p]&inc[q])>=2:tris.append((apex,p,q))
        E=[]
        for u in GRID:
            t=l+(r-l)*u
            v=[tuple(p+t*q for p,q in zip(a,b))for a,b in pts]
            mass=0;M=[0,0,0]
            for i,j,k in tris:
                a,b,c=v[i],v[j],v[k];z=abs(det(a,b,c));mass+=z
                for h in range(3):M[h]+=z*(a[h]+b[h]+c[h])
            assert t==0 or mass>0
            b=[h*t if varies(i) else h for i,h in enumerate(offs)]
            # Four times six-volume is the common centroid denominator.
            slack=[4*mass*b[k]-dot(normal[k],M) for k in range(n)]
            E.append([[offs[i]*slack[j]-dot(normal[i],normal[j])*slack[i] if i!=j else Q(1) for j in range(n)]for i in range(n)])
        def fixed(e,t):
            number=sum(min(row)>0 for row in e)
            if number<2:
                S=[i for i,row in enumerate(e) if min(row)>0];deg=[i for i,row in enumerate(e) if min(row)==0]
                if len(S)==1 and not deg and all(len(vs)>=3 for vs in faces):
                    feet=[tuple(v*(t if varies(i) else 1) for v in p) for i,p in enumerate(normal)]
                    den=lcm(*(Q(v).denominator for p in feet for v in p));feet=[[int(v*den) for v in p]for p in feet]
                    from verify_near import verify
                    try:c,out=verify(feet)
                    except AssertionError:pass
                    else:
                        if len(out['stable'])==1:
                            Path('witness.json').write_text(json.dumps(dict(feet=feet,result=out)));raise SystemExit('EXACT MONOSTABLE')
                return False
            stats['minimum_proved']=min(stats['minimum_proved'],number)
            return True
        stats['points']+=2
        for e,t in [(E[0],l),(E[-1],r)]:
            if t and not fixed(e,t):stats['unresolved']+=1
        coeff=[[tuple(sum(row[h]*E[h][i][j] for h in range(5)) for row in B)for j in range(n)]for i in range(n)]
        def split(v):
            a=[v[0]];b=[v[-1]]
            for h in range(4):
                v=[(x+y)/2 for x,y in zip(v,v[1:])];a.append(v[0]);b.append(v[-1])
            return tuple(a),tuple(reversed(b))
        def cover(C,left,right,rem):
            safe=sum(all(min(p)>=0 and max(p)>0 for p in row) for row in C)
            if safe>=2:
                stats['minimum_proved']=min(stats['minimum_proved'],safe);return
            ab=[[split(v) for v in row]for row in C]
            m=(left+right)/2;e=[[p[0][-1]for p in row] for row in ab]
            if not fixed(e,m):stats['unresolved']+=1
            stats['points']+=1
            if not rem:
                stats['unresolved']+=1;return
            stats['subdivisions']+=1
            for k,(ll,rr) in enumerate(((left,m),(m,right))):cover([[p[k]for p in row]for row in ab],ll,rr,rem-1)
        cover(coeff,l,r,depth);stats['chambers']+=1
    return stats
if __name__=='__main__':
    import sys
    cfg=argparse.ArgumentParser();cfg.add_argument('--drop',type=int,nargs='+',default=[1,9,10]);cfg.add_argument('--faces',type=int,nargs='+',default=list(range(13)));cfg.add_argument('--lo',type=Q,default=Q(1,2));cfg.add_argument('--hi',type=Q,default=Q(3,2));cfg.add_argument('--all-positive',action='store_true');args=cfg.parse_args()
    assert 0<args.lo<args.hi
    for drop in args.drop:
        from verify_near import verify
        _,control=verify(RES[:drop]+RES[drop+1:])
        assert len(control['stable'])==2 and control['faces']==13
        for face in args.faces:
            if args.all_positive:
                for rev in (False,True):
                    rec=dict(drop=drop,face=face,reciprocal=rev,**scan(RES[:drop]+RES[drop+1:],face,Q(0),Q(1),8,rev))
                    print(json.dumps(rec),flush=True)
                    assert not rec['unresolved']
                continue
            rec=dict(drop=drop,face=face,lo=str(args.lo),hi=str(args.hi),**scan(RES[:drop]+RES[drop+1:],face,args.lo,args.hi,8))
            print(json.dumps(rec),flush=True)
