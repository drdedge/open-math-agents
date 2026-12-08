"""Cover every placement of an axial depth-four minimizer on a six-orbit tree."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
RESEARCH=HERE.parent.parent
sys.path.insert(0,str(RESEARCH/'rotational-rings'))
from strips_driver import bounds,cosine,Q
sys.path.insert(0,str(RESEARCH/'twelve-two-centroid'))
from classify_full import forest,size,parents

# Bit i of a mask permits arbitrary direct children of the ith path normal.
# The second integer permits arbitrary two-step descendants of that path normal.
families=((24,0),(0,2),(8,3),(16,4))

def covers(parent,depth,tip,mask,grand):
    path=[tip]
    while path[-1]:path.append(parent[path[-1]-1])
    path.reverse()
    for i in range(1,7):
        if i in path or depth[i]<=3:continue
        j=i;steps=0
        while j not in path:
            j=parent[j-1];steps+=1
        level=path.index(j)
        if steps==1 and mask&(1<<level):continue
        if steps==2 and level==grand:continue
        return False
    return True

def topology():
    ids={shape:i for i,shape in enumerate(forest(12,1))}
    assert len(ids)==12486 and len(forest(6,1))==48
    surviving=[]
    for tree in forest(6,1):
        parent=parents(tree);depth=[0]
        for p in parent:depth.append(depth[p]+1)
        if max(depth)<4 or (max(depth)==4 and depth.count(4)==1):continue
        full=tuple(sorted(tree+tree,key=lambda row:(size(row),row)))
        index=ids[full];surviving.append(index)
        for tip,d in enumerate(depth):
            if d==4:assert any(covers(parent,depth,tip,*f) for f in families), (index,tip)
        print(index,tuple(parent),'depth-four minimizers covered',flush=True)
    assert surviving==[1120,1122,7629,7642,7692,7699,7705,7710,7714,7717,7719]

def main():
    if not __debug__:raise RuntimeError('Enable assertions.')
    topology()
    for angle in (15,55):
        assert 3*cosine(angle)[1]*cosine((180-angle)//4)[1]**4<Q**5
    assert 20*cosine(36)[1]**5<7*Q**5
    table=''.join(f'{l} {h}\n' for l,h in map(bounds,range(721)))
    with tempfile.TemporaryDirectory() as temp:
        exe=Path(temp)/'check'
        subprocess.run(['c++','-O3','-std=c++17',str(HERE/'depth_four.cpp'),'-o',str(exe)],check=True)
        for mask,grand in families:
            result=subprocess.run([str(exe),str(mask),str(grand)],input=table,check=True,text=True,stdout=subprocess.PIPE)
            m=re.fullmatch(r'nodes (\d+) moments (\d+) products (\d+) sums (\d+)\s*',result.stdout)
            assert m
            nodes,moments,products,sums=map(int,m.groups())
            assert nodes==2*(moments+products+sums)-1 and moments>0
            print(f'child mask {mask}, grandchild level {grand}: {result.stdout.strip()}',flush=True)
if __name__=='__main__':main()
