"""Rational constants for the height-seven projection closing-arc proof."""

from fractions import Fraction

from separation_check import ERROR_TOLERANCE
from spherical_caps_check import cosine_series


def pi_lower():
    # Machin's formula with opposite directed alternating bounds.
    return (16*sum((-1)**j*Fraction(1, 5)**(2*j+1)/(2*j+1) for j in range(8))
            -4*sum((-1)**j*Fraction(1, 239)**(2*j+1)/(2*j+1) for j in range(5)))


def check_order(threshold, transverse_ratio, min_norm, min_shifted_norm):
    """Check that the weakly projected chain must follow the polygon boundary."""
    error = 2*threshold**2/(1-threshold**2)
    separation = ERROR_TOLERANCE/2
    gap = ERROR_TOLERANCE**2/32
    assert Fraction(99, 100)/(1-threshold**2) < Fraction(999, 1000)**2
    assert separation+error < ERROR_TOLERANCE and separation**2 > 2*error
    assert gap < min(ERROR_TOLERANCE, Fraction(1, 1000))
    assert gap+error < separation*(separation-gap)/2
    assert 9*transverse_ratio*min_norm**2 <= 1
    epsilon = error/min_norm
    assert min_norm-epsilon > min_shifted_norm
    assert 2*epsilon/min_shifted_norm < gap


def check_closing_edge(limit, c_upper, projected_edge, physical_edge, removed):
    d2 = (limit-1)**2/(4*limit)
    assert c_upper**2 >= (limit+1)**2/(4*limit)
    assert 1/c_upper > projected_edge and 3*projected_edge < 1
    assert 9*(1-projected_edge**2) > d2*projected_edge**2
    assert 1+(9+d2)*projected_edge**2-6*c_upper*projected_edge > 0
    assert projected_edge**2*(1-removed**2) > physical_edge**2
    assert removed/physical_edge < Fraction(1, 2)


def angle_upper(base, power, bound):
    assert 0 < cosine_series(bound, 6)**power < base
    return bound


def main():
    limit = Fraction(29, 10)
    removed = ERROR_TOLERANCE/80
    check_order(removed, limit, Fraction(1, 6), Fraction(1, 7))
    projected_edge = Fraction(1994, 10000)
    physical_edge = Fraction(1993, 10000)
    check_closing_edge(limit, Fraction(11451, 10000), projected_edge, physical_edge, removed)
    alpha = angle_upper(physical_edge, 1, Fraction(137016, 10**5))
    beta = angle_upper(physical_edge, 8, Fraction(61391, 10**5))
    assert alpha+8*beta+28*removed/physical_edge < 2*pi_lower()
    print(f"Height-seven excluded at transverse ratio ≤{limit} and elongation ≥{9/removed**2}")

    removed = ERROR_TOLERANCE/128
    check_order(removed, Fraction(9), Fraction(1, 9), Fraction(1, 10))
    root_asymmetry = Fraction(33, 16)
    reach = Fraction(4848, 10000)
    assert (1-removed**2)/root_asymmetry**2 > reach**2
    assert removed/reach < Fraction(1, 2)
    angle = angle_upper(reach, 7, Fraction(4471, 10000))
    assert 7*angle + 28*removed/reach < pi_lower()
    print(f"Height-seven excluded at root asymmetry ≤{root_asymmetry} and elongation ≥{9/removed**2}")

    limit = Fraction(21, 5)
    removed = ERROR_TOLERANCE/96
    check_order(removed, limit, Fraction(1, 7), Fraction(1, 8))
    edge = Fraction(1662, 10000)
    check_closing_edge(limit, Fraction(126868, 10**5), Fraction(16625, 10**5), edge, removed)
    root_asymmetry = Fraction(9, 4)
    reach = Fraction(44443, 10**5)
    assert (1-removed**2)/root_asymmetry**2 > reach**2
    error = 28*removed/edge
    first = angle_upper(reach, 6, Fraction(50830, 10**5))
    assert 6*first+error < pi_lower()
    close = angle_upper(edge, 1, Fraction(140383, 10**5))
    for i, before, after in (
        (6, first, angle_upper(edge/reach, 2, Fraction(91282, 10**5))),
        (7, angle_upper(reach, 7, Fraction(47212, 10**5)), angle_upper(edge/reach, 1, Fraction(118752, 10**5))),
    ):
        assert reach**8 > edge**i
        assert i*before + (8-i)*after + close + error < 2*pi_lower()
    print(f"Height-seven excluded at transverse ratio ≤{limit}, root asymmetry ≤{root_asymmetry}, "
          f"and elongation ≥{9/removed**2}")


if __name__ == "__main__":
    main()
