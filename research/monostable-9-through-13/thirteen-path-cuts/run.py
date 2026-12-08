"""Verify the recorded continuous-family certificates and their exact coverage."""
from pathlib import Path
import sys,json,itertools
if not __debug__:raise RuntimeError("Run with assertions enabled.")
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
import intervals
from path_control import verify as check_control
def verify_path(ns,bs,vertices,faces,adj,data,path,stage):
    if stage in (10,15,20):
        ok,_=intervals.verify(ns,faces,adj,path,data,stage);assert ok
    elif stage in (21,22,23,27):
        from trace_planes import make,prove
        for chart in ([0,1] if stage==27 else [None]):
            tip={22:0,23:2}.get(stage,1)
            ok,_=prove(*make(ns,bs,vertices,faces,adj,path,data,chart,tip=tip),depth=27 if stage==27 else 21);assert ok
    elif stage in (30,31,32,33):
        from trace_planes import make
        from enclosed_coefficients import prove as bounded_proof
        for corner_chart in ([0,1] if stage==32 else [None]):
            chart=make(ns,bs,vertices,faces,adj,path,data,corner=corner_chart,edge_tests=stage!=30)
            ok,_=bounded_proof(*chart,depth=24 if stage==31 else 30,maxnodes={30:1500,31:300,32:2000,33:2500}[stage],condition=stage==33);assert ok
    else:assert stage==0

def main():
    if sys.argv[1:] not in ([],["--closest"]):raise SystemExit("Expected no option or --closest.")
    closest_only=bool(sys.argv[1:])
    records=json.loads((D/'certificates.json').read_text());hist={};covered_close=0
    close=intervals.close();assert len(close)==38
    assert len(records)==91
    for (ij,row),expected in zip(records,itertools.combinations(range(14),2)):
        assert tuple(ij)==expected
        if closest_only and not any(i==expected for i,p in close):continue
        ns,bs,pts,faces,adj,data=intervals.base_control(ij);vertices=list(pts)
        paths=[(a,b,c) for b in range(20) for a,c in itertools.combinations(sorted(adj[b]),2) if c not in adj[a]]
        assert len(row)==len(paths)
        for entry,path in zip(row,paths):
            a,b,c,stage=entry;assert (a,b,c)==path
            if closest_only and (tuple(ij),path) not in close:continue
            verify_path(ns,bs,vertices,faces,adj,data,path,stage)
            hist[stage]=hist.get(stage,0)+1
            covered_close+=bool(stage) and (tuple(ij),path) in close
    total=38 if closest_only else 4917
    assert sum(hist.values())==total and covered_close==38
    control=json.loads((D/'control.json').read_text());assert check_control(control)==control['verified']
    print(json.dumps(dict(families=total,certified=total-hist.get(0,0),closest_certified=covered_close,by_stage=hist,control=control['verified']),indent=2))
if __name__=='__main__':main()
