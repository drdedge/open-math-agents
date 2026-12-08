from pathlib import Path
from itertools import groupby
import sys,json
if not __debug__:raise RuntimeError('Run with assertions enabled.')
D=Path(__file__).resolve().parent
sys.path.insert(0,str(D))
from cone import prep,certify
def main():
    prior=json.loads((D.parent/'thirteen-four-coplanar-cuts/depth18.json').read_text())
    cases=[r[:3] for r in prior if not r[3]]
    assert len(cases)==364
    records=[]
    for ij,rows in groupby(cases,key=lambda r:r[:2]):
        control=prep(ij,1024)
        for i,j,mask in rows:
            records.append([i,j,mask,*certify(control,mask,12,1000)])
    assert records==json.loads((D/'depth12.json').read_text())
    passed=sum(r[3] for r in records)
    print(json.dumps(dict(tested=len(cases),additional_certified=passed,combined_certified=6925+passed,open=364-passed)))
if __name__=='__main__':main()
