"""A capped tilt following the first shared child excludes a depth-five family."""
from fractions import Fraction as F
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path[:0] = [str(ROOT/"eleven-face"), str(ROOT/"nine-weighted")]
from verify import trees
from shape205 import cosine


def power(degrees, terms):
    return max(0, cosine(F(degrees, terms))[1])**terms


def constants():
    # Machin identity, enclosed by alternating arctangent series, checks the
    # pi approximation used by shape205.cosine in its rational Taylor intervals.
    def atan_inverse(q):
        low=sum(F((-1)**i,(2*i+1)*q**(2*i+1)) for i in range(8))
        return low,low+F(1,17*q**17)
    lo,hi=atan_inverse(5)
    low,high=atan_inverse(239)
    assert F(314159265,10**8)<16*lo-4*high<=16*hi-4*low<F(314159266,10**8)
    sec=1/cosine(26)[0]
    tan=sec*cosine(64)[1]
    assert power(180,5)<F(353,1000) and power(180,4)<F(269,1000)
    assert sec*power(206,6)<F(353,1000) and sec*power(206,5)<F(269,1000)
    assert sec*power(154,3)<F(272,1000)
    assert -1+3*power(90,6)*tan<F(272,1000)
    assert 20*353+7*272<9*1000


def profile(tree):
    """Relative depths, including the current vertex at zero."""
    return (0,*(d+1 for child in tree for d in profile(child)))


def eligible(pivot):
    levels=profile(pivot)
    return max(levels)<=5 and levels.count(5)<=2 and any(
        all(max(profile(other))<=1 for j,other in enumerate(pivot) if j!=i)
        for i in range(len(pivot)))


def verify_all():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    constants()
    result={}
    for n,expected in [(10,563),(11,1238),(12,2666),(13,5620)]:
        result[n]={i for i,t in enumerate(trees(n))
                   if eligible(t) or (len(t)==1 and eligible(t[0]))}
        assert len(result[n])==expected
        print(f"{n} faces: {expected} canonical trees satisfy the capped-tilt criterion.")
    return result


if __name__=="__main__":
    verify_all()
