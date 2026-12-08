"""Replay every selected exact edge-cut certificate."""
from pathlib import Path
import sys,json,itertools
if not __debug__:
    raise RuntimeError("Run with assertions enabled.")
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from bounds import base_control,verify
from control import verify as control_verify
def main():
    records=json.loads((D/'certificates.json').read_text())
    assert len(records)==91
    coverage={}
    for (ij,row),expected in zip(records,itertools.combinations(range(14),2)):
        assert tuple(ij)==expected
        ns,bs,pts,faces,adj,data=base_control(ij);assert len(pts)==20
        edges=[(i,j) for i,j in itertools.combinations(range(20),2) if j in adj[i]]
        assert len(edges)==len(row)==30
        for (i,j),(ff,gg,stage) in zip(edges,row):
            assert sorted(faces[i])==ff and sorted(faces[j])==gg
            if stage in (8,16):
                ok,_=verify(ns,faces,adj,i,j,data,stage);assert ok
            elif stage==21:
                from distance_charts import make as chart,run as prove
                for start,end in [(i,j),(j,i)]:
                    ok,_=prove(*chart(ns,bs,faces,adj,start,end,data),21);assert ok
            else:assert stage==0
            coverage[stage]=coverage.get(stage,0)+1
    assert coverage=={8:2585,16:57,21:88}
    control=json.loads((D/'control.json').read_text());assert control_verify(control)==control['verified']
    print(json.dumps(dict(families=2730,certified=2730-coverage.get(0,0),by_stage=coverage,control=control['verified']),indent=2))
if __name__=='__main__':main()
