"""Transfer exactly replayed eleven-label certificates through weak padding."""
import ast,gzip,json,os,sys
from functools import cache
from collections import Counter
from pathlib import Path
here=Path(__file__).resolve().parent
base=here.parents[1]/'eleven-face'
sys.path.insert(0,str(base))
os.chdir(base)
import verify,adaptive
def canon(ts):return tuple(sorted(ts,key=lambda t:(verify.size(t),t)))
@cache
def aug(t,root=True):
    out=set()
    if root:out.add(canon([*t,()]))
    for i,c in enumerate(t):
        rest=t[:i]+t[i+1:]
        for m in range(1<<len(c)):
            left=tuple(v for j,v in enumerate(c) if m>>j&1)
            right=tuple(v for j,v in enumerate(c) if not (m>>j&1))
            out.add(canon((*rest,left,right)))
        for cc in aug(c,False):out.add(canon((*rest,cc)))
    return out
def word(t):return '('+''.join(sorted(map(word,t)))+')'
def main():
    direct=verify.verified_direct()
    db=adaptive.load2()
    adaptive.generating=False
    adaptive.leaves=json.loads((base/'adaptive_weights.json').read_text())
    for key,v in adaptive.leaves.items():
        par,checks=ast.literal_eval(key)
        assert adaptive.check_pd(adaptive.integer_matrix(par,checks,v))
    covered={t for t in verify.trees(11) if adaptive.solve3(db,t,direct)}
    print('eleven',len(covered),flush=True)
    for n in [10,9]:
        available=set(verify.trees(n+1));new=set();audit={};tally=Counter()
        for t in verify.trees(n):
            options=aug(t)
            assert options<=available
            choices=options&covered
            local=adaptive.solve3(db,t,direct)
            tally[bool(choices),local]+=1
            if choices or local:
                new.add(t)
                audit[word(t)]=word(min(choices)) if choices else 'direct'
        covered=new
        (here/f'covered-{n}.json').write_text(json.dumps(audit,indent=1)+'\n')
        print(n,len(covered),len(verify.trees(n)),'(padding,direct)',dict(tally),flush=True)
        print(sorted(Counter(max(map(len,verify.paths(t))) for t in covered).items()),flush=True)
    with gzip.open(base.parent/'nine-grams/nine.json.gz','rt') as stream:
        independent=json.load(stream)
    def parentword(p,i=0):
        return '('+''.join(sorted(parentword(p,j) for j,a in enumerate(p,1) if a==i))+')'
    independent={parentword(row['parents']) for row in independent}
    print('nine transferred outside existing nine-face coverage',len(set(map(word,covered))-independent))
if __name__=='__main__':main()
