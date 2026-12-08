"""Incrementally enumerate sandwich misses and persist exact interval certificates."""
from collections import Counter
from itertools import combinations
from pathlib import Path
import argparse,json,sqlite3,sys
if not __debug__:raise RuntimeError('Run with assertions enabled.')
D=Path(__file__).resolve().parent;sys.path.insert(0,str(D))
from interval_bounds import *
def database():
    con=sqlite3.connect(':memory:')
    con.execute('PRAGMA journal_mode=WAL')
    con.execute('CREATE TABLE IF NOT EXISTS controls (i INTEGER,j INTEGER,patterns INTEGER,covered INTEGER,PRIMARY KEY(i,j))')
    con.execute('CREATE TABLE IF NOT EXISTS residual (i INTEGER,j INTEGER,mask INTEGER,PRIMARY KEY(i,j,mask))')
    con.execute('CREATE TABLE IF NOT EXISTS checked (i INTEGER,j INTEGER,mask INTEGER,depth INTEGER,proven INTEGER,boxes INTEGER,PRIMARY KEY(i,j,mask,depth))')
    return con

def audit(verts,faces,adj,group,n,h,W,M):
    gap=[dot(n,v)-h for v in verts];assert all(gap)
    assert {i for i,g in enumerate(gap) if g>0}==set(group)
    edges,tris,active=piece(faces,adj,group);cuts=[]
    for i,j in edges:
        t=gap[i]/(gap[i]-gap[j]);cuts.append(tuple(a+t*(b-a) for a,b in zip(verts[i],verts[j])))
    local=[verts[i] for i in group]+cuts;remain=W;moment=[4*x for x in M]
    for tet in tris:
        v=[local[i] for i in tet];w=abs(volume(*v));assert w>0
        remain-=w;moment=[m-w*sum(row) for m,row in zip(moment,zip(*v))]
    kept={v:faces[i] for i,v in enumerate(verts) if i not in group}
    kept.update({v:(faces[i]&faces[j])|{12} for v,(i,j) in zip(cuts,edges)})
    apex=tuple(sum(row)/len(kept) for row in zip(*kept))
    w2=0;m2=[0]*3
    for f in range(13):
        poly=[v for v in kept if f in kept[v]];assert len(poly)>=3
        mid=tuple(sum(row)/len(poly) for row in zip(*poly))
        for a,b in combinations(poly,2):
            if len(kept[a]&kept[b])!=2:continue
            w=abs(volume(apex,mid,a,b));w2+=w;m2=[m+w*sum(row) for m,row in zip(m2,zip(apex,mid,a,b))]
    assert remain==w2 and moment==m2

def build(con,ij,ns,bs,verts,faces,adj,W,M):
    hulls=sandwich.Hulls(verts,faces,ns,W,M)
    count=covered=0;missing=[];audited=False
    for group,n,h in sandwich.pattern_planes(verts,[set(adj[i]) for i in range(20)],faces):
        if group is None:break
        count+=1
        if len(hulls.check(group))>=2:covered+=1;continue
        if not audited:audit(verts,faces,adj,group,n,h,W,M);audited=True
        missing.append((*ij,sum(1<<k for k in group)))
    hulls.reset()
    with con:
        con.executemany('INSERT OR IGNORE INTO residual VALUES(?,?,?)',missing)
        con.execute('INSERT OR IGNORE INTO controls VALUES(?,?,?,?)',(*ij,count,covered))

def summary(con,depth):
    ctrl,eligible,sandwich_count=con.execute('SELECT count(*),coalesce(sum(patterns),0),coalesce(sum(covered),0) FROM controls').fetchone()
    done,proved=con.execute('SELECT count(*),coalesce(sum(proven),0) FROM checked WHERE depth=?',(depth,)).fetchone()
    return dict(controls=ctrl,enumerated=eligible,sandwich=sandwich_count,interval_tested=done,interval_certified=proved,depth=depth)

def main():
    parser=argparse.ArgumentParser();parser.add_argument('--depth',type=int,default=12);parser.add_argument('--status',action='store_true');args=parser.parse_args();assert args.depth==12
    con=database()
    if args.status:print(json.dumps(summary(con,args.depth)));return
    assert 0<=args.depth<=16
    for ij in combinations(range(14),2):
        exists=con.execute('SELECT patterns,covered FROM controls WHERE i=? AND j=?',ij).fetchone()
        if exists:
            n,=con.execute('SELECT count(*) FROM checked WHERE i=? AND j=? AND depth=?',(*ij,args.depth)).fetchone()
            if n==exists[0]-exists[1]:continue
        ns=[n for i,n in enumerate(sandwich.base.N) if i not in ij];bs=[dot(n,n) for n in ns]
        pts,W,M=sandwich.base.geom(ns,bs);verts=list(pts);faces=list(pts.values())
        adj={i:[j for j in range(20) if i!=j and len(faces[i]&faces[j])==2] for i in range(20)}
        if not exists:build(con,ij,ns,bs,verts,faces,adj,W,M)
        data=moments(ns,bs,pts,W,M,16)
        pending=con.execute('SELECT mask FROM residual WHERE i=? AND j=? AND mask NOT IN (SELECT mask FROM checked WHERE i=? AND j=? AND depth=?) ORDER BY mask',(*ij,*ij,args.depth)).fetchall()
        for (mask,) in pending:
            group=tuple(i for i in range(20) if mask&(1<<i));ok,n=verify(ns,faces,adj,group,data,args.depth)
            with con:con.execute('INSERT OR REPLACE INTO checked VALUES(?,?,?,?,?,?)',(*ij,mask,args.depth,int(ok),n))
        print(ij,json.dumps(summary(con,args.depth)),flush=True)
    result=summary(con,args.depth)
    assert result['controls']==91 and result['enumerated']==7289 and result['sandwich']==5550 and result['interval_tested']==1739
    ledger=[list(row) for row in con.execute('SELECT i,j,mask,proven,boxes FROM checked WHERE depth=12 ORDER BY i,j,mask')]
    expected=json.loads((D/'depth12.json').read_text())
    assert ledger==expected
    result['combined_certified']=result['sandwich']+result['interval_certified']
    result['open']=result['enumerated']-result['combined_certified']
    print('complete',json.dumps(result),flush=True)
if __name__=='__main__':main()
