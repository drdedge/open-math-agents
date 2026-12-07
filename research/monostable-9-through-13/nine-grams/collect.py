import gzip,json,sys
from pathlib import Path
best={}
for name in sys.argv[1:]:
    for line in Path(name).read_text().splitlines():
        data=json.loads(line)
        if not data['proof']:continue
        rec={k:data[k]for k in ('parents','proof')}
        rec['mode']=data.get('mode','min' if 'min' in Path(name).name else 'plain')
        key=tuple(rec['parents'])
        if key not in best or len(str(rec))<len(str(best[key])):best[key]=rec
Path(__file__).with_name('nine.json.gz').write_bytes(gzip.compress(json.dumps(list(best.values()),separators=(',',':')).encode(),mtime=0))
print(len(best))
