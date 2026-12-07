"""Verify every canonical blocker tree for four through eight genuine facets."""
import ast,gzip,json,os,sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from verify_cap import replay
sys.path.insert(0,str(HERE.parent))
from face_tree_sweep import adaptive,verified_direct,check_tilt,trees,angular
def shape(t):return '('+''.join(sorted(map(shape,t)))+')'
def encode(parents):
    def visit(i):return '('+''.join(sorted(visit(j) for j,p in enumerate(parents,1) if p==i))+')'
    return visit(0)
def main():
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    os.chdir(HERE.parent/'eleven-face')
    db=adaptive.load2();direct=verified_direct()
    adaptive.generating=False
    adaptive.leaves=json.loads(Path('adaptive_weights.json').read_text())
    for key,weights in adaptive.leaves.items():
        p,queries=ast.literal_eval(key)
        assert adaptive.check_pd(adaptive.integer_matrix(p,queries,weights))
    tilt=check_tilt()
    supplementary=set()
    for f in sorted(HERE.glob('cert-*.json.gz')):
        replay(f)
        supplementary.add(encode(json.loads(gzip.decompress(f.read_bytes()))['parents']))
    for n,expected in ((4,4),(5,9),(6,20),(7,48),(8,115)):
        ts=trees(n)
        assert len(ts)==expected==len(set(ts))
        rest={shape(t) for t in ts if not angular(t,tilt) and not adaptive.solve3(db,t,direct)}
        assert rest==(supplementary if n==8 else set())
        print(f'{n} faces: all {expected} rooted shapes excluded.')
if __name__=='__main__':main()
