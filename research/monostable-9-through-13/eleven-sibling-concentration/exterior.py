"""Rational bounds and scope of the shallow exterior mass condition."""
from fractions import Fraction as F
from pathlib import Path
import runpy
import json

here = Path(__file__).resolve().parent
root = here.parent


def main():
    trig = runpy.run_path(str(root / 'ten-349-root-orders/leaf_height.py'))['trig']
    for i in range(6160, 8210):
        q0, q1 = F(i, 10000), F(i + 1, 10000)
        # theta=4 atan(q) is in the second quadrant, where sine decreases.
        c0, s0 = trig(q0)
        c1, s1 = trig(q1)
        assert c1 < c0 < 0 and 0 < s1 < s0
        assert (1-s1) / (2*(1+q0*q0)**2) < F(1, 9)
    assert F(27, 64) < F(13, 20)**2
    assert (F(13, 75)-F(1, 9))/(F(13, 20)-F(1, 9)) == F(56, 485)
    assert (F(13, 75)-F(7, 243))*27/20 == F(439, 2250)

    enum = runpy.run_path(str(root / 'eleven-face/verify.py'))
    for n, expected in [(10, 7), (11, 14), (12, 26), (13, 45)]:
        qualified = []
        for i, tree in enumerate(enum['trees'](n)):
            depths = list(map(len, enum['paths'](tree)))
            if (max(depths) == 5 and depths.count(3) == 1 and
                    depths.count(4) == 1 and depths.count(5) >= 3):
                qualified.append(i)
        assert len(qualified) == expected
        if n in (11,12):
            later = json.loads((root/'capped-anchor-tilt/new-indices.json').read_text())[str(n)]
            assert not set(qualified).intersection(later)
        print(n, 'faces:', len(qualified), 'qualifying shapes')
    print('2,050 inclination boxes and the exterior source-mass bounds verified.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled.')
    main()
