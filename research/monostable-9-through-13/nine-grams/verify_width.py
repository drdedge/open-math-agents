"""Verify a rank-three height-four model containing the specified section disk."""
from fractions import Fraction
from pathlib import Path
import json
from verify_full import verify,dot
def main():
    row=json.loads(Path(__file__).with_name('width_witness.json').read_text())
    assert row['parents']==[0,0,1,2,3,4,5,6]
    assert verify(row)==list(range(9))
    points=row['points'];root=points[0];size=dot(root,root)
    for v in points:
        height=Fraction(dot(root,v),size)
        horizontal_square=Fraction(dot(v,v),size)-height**2
        slack=1-Fraction(101,148)*height
        assert slack>0 and slack**2>Fraction(169,100)*horizontal_square
    print('Strict disk inclusion with radius 13/10 at height 101/148 and root norm one.')
if __name__=='__main__':main()
