"""Verify the rational support bounds in the tree 395 azimuth argument."""
from fractions import Fraction as F
from math import comb


def positive_on_unit_interval(coefficients, subdivisions):
    """Use the substitution q=(i+(i+1)t)/(subdivisions*(1+t))."""
    degree = len(coefficients) - 1
    for i in range(subdivisions):
        for power in range(degree + 1):
            coefficient = sum(
                a * subdivisions ** (degree - h) * comb(h, j)
                * i ** (h - j) * (i + 1) ** j * comb(degree - h, power - j)
                for h, a in enumerate(coefficients)
                for j in range(max(0, power - degree + h), min(power, h) + 1)
            )
            assert coefficient > 0


def main():
    length = F(11181, 10000)
    assert length ** 2 > F(5, 4)
    x = F(251, 400)
    assert F(1, 2) < x < 1 and 4 * x ** 3 - 3 * x > -1 / length
    shallow, trunk, leaf = F(553, 2000), F(27, 100), F(705, 2000)
    assert length * x ** 3 < shallow

    # D=(1+q^2)^2, N=-1-2q+6q^2+2q^3-q^4, in ascending powers.
    denominator = [1, 0, 2, 0, 1, 0, 0, 0, 0]
    squared = [1, 0, 4, 0, 6, 0, 4, 0, 1]
    numerator = [-1, -2, 6, 2, -1, 0, 0, 0, 0]
    positive_on_unit_interval([trunk * s - n for s, n in zip(squared, numerator)], 5)
    positive_on_unit_interval([
        2 * leaf * s - n - length * d
        for s, n, d in zip(squared, numerator, denominator)
    ], 10)

    required = F(39, 140)
    assert max(F(1, 4), trunk, shallow) < required < leaf
    assert (20 * leaf + 7 * required) / 27 == F(1, 3)
    assert 2 * (F(1, 4) - required) == -F(2, 35)
    assert (F(11, 3) + F(953, 1000)) ** 2 > F(64, 3)
    assert 1 - F(953, 1000) ** 2 > F(3, 10) ** 2
    assert F(2, 35) * F(1, 10) == F(1, 175)
    print("Verified tree 395 support bounds and the strict -2/35 azimuth bound.")
    leaf_mass = (F(1, 3) - shallow) / (leaf - shallow)
    assert leaf_mass == F(341, 456)
    assert leaf_mass - F(20, 27) == F(29, 4104)
    print("Verified tree 349 tilted support and the total and individual leaf mass bounds.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    main()
