from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from sandwich import Hulls,base,dot,combinations
def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    all_paths=covered=0
    for deleted in combinations(range(14),2):
        ns=[a for i,a in enumerate(base.N) if i not in deleted]
        hs=[dot(a,a) for a in ns]
        pts,weight,moment=base.geom(ns,hs)
        vs,faces=list(pts),list(pts.values())
        adj=[{j for j in range(20) if i!=j and len(f&faces[j])==2} for i,f in enumerate(faces)]
        hulls=Hulls(vs,faces,ns,weight,moment)
        successes=[]
        for b in range(20):
            for a,c in combinations(sorted(adj[b]),2):
                if c in adj[a]:continue
                all_paths+=1
                if len(hulls.check((a,b,c)))>=2:
                    successes.append((a,b,c))
        print(deleted,successes,flush=True)
        covered+=len(successes)
        hulls.reset()
    assert (covered,all_paths)==(4351,4917)
    print('overall',covered,'of',all_paths)
if __name__=='__main__':main()
