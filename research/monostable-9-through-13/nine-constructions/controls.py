"""Retain and verify three rational controls from each completed search."""
from search import ROOT,certify
import json
out=[]
for kind,name in [('unrestricted','best.json'),('separated','sep-best.json')]:
    seen=set()
    for e in json.loads((ROOT/name).read_text()):
        if e['index'] in seen:continue
        r=certify(e)
        if not r:continue
        feet=r.pop('integer_feet')
        out.append(dict(source=kind,index=e['index'],integer_feet=feet,result=r))
        seen.add(e['index'])
        if len(seen)==3:break
(ROOT/'rational-controls.json').write_text(json.dumps(out,separators=(',',':')))
