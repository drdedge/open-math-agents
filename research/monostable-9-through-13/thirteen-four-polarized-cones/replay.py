from pathlib import Path
from itertools import groupby
import json,sys
if not __debug__:raise RuntimeError('Run with assertions enabled.')
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from coeffcone import prep,certify
STAGES={1:(1024,15,2000,False),2:(1024,12,1500,True),3:(65536,28,20000,True)}
def main():
    ledger=json.loads((D/'certificates.json').read_text())
    prior=json.loads((D.parent/'thirteen-four-cone-cuts/depth12.json').read_text())
    expected=[r[:3] for r in prior if not r[3]]
    assert len(expected)==288 and [r[:3] for r in ledger]==expected
    counts=[0]*4
    for ij,rows in groupby(ledger,key=lambda r:r[:2]):
        controls={}
        for i,j,mask,stage,boxes,cells in rows:
            counts[stage]+=1
            if stage==0:
                assert boxes==cells==0
                continue
            grid,depth,budget,graph=STAGES[stage]
            if grid not in controls:controls[grid]=prep(ij,grid)
            assert certify(controls[grid],mask,depth,budget,graph)==(1,boxes,cells),(i,j,mask)
    print(json.dumps(dict(stage_counts=counts,combined_certified=7289-counts[0],open=counts[0])))
if __name__=='__main__':main()
