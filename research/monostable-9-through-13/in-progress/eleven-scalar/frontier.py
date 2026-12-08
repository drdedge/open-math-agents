from pathlib import Path
import runpy,json
h=Path(__file__).resolve().parent
T=h.parents[1]
v=runpy.run_path(str(T/'scalar-source-padding/replay.py'))['census']()
p={11:json.loads((h/'predicted-11.json').read_text())}
print('missing11',sorted(set(p[11])-v[11]),flush=True)
for k,s in v.items():(h/f'scalar-{k}.json').write_text(json.dumps(sorted(s)))
