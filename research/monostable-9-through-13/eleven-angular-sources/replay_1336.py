"""Independent supplementary whole-tree exclusion. Uses the frozen angular checker."""
import sys
from pathlib import Path
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE))
from replay import verify

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Run without -O')
    tree,count=verify(HERE/'strongangle-1336-0_1_2_3_5.gz',1336,-1,[0,1,2,3,5])
    assert tree==[0,1,1,3,3,5,6,6,8,9] and count==102
    print('whole-tree exclusion 1336:',tree)
    print('Sources 0, 1, 2, 3, 5; positive-definite integer blocks:',count)
