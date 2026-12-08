"""Outward strip widths for a six-link chain near its axial endpoint."""
from functools import lru_cache
from pathlib import Path
from fractions import Fraction
from math import ceil, floor
import sys

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'endpoint'))
from trig import PILO, trig

SCALE = 10**6
GRID = 32  # intervals per degree
HEIGHTS = 192
MAX_DEPTH = trig(Fraction(180, 7))[1] ** 7


def ceil_div(num, den):
    return -((-num) // den)


def upper_product(a, b):
    return ceil_div(a*b, SCALE)


@lru_cache(None)
def cosine_table():
    entries = [trig(Fraction(k, GRID)) for k in range(180*GRID+1)]
    return np.array([(max(-SCALE, floor(lo*SCALE)), min(SCALE, ceil(hi*SCALE)))
                     for lo, hi in entries], dtype=np.int64).T


def upper_power(x, power):
    result = SCALE
    for _ in range(power):
        result = upper_product(result, x)
    return result


def inclination_rows(index, bounds, lower_depth, upper_depth, energy_limit):
    cosine_low, cosine_high = cosine_table()
    a = np.arange(180*GRID, dtype=np.int64)
    b = a+1
    prefix = upper_power(cosine_high[a//index], index)
    suffix = upper_power(cosine_high[(180*GRID-b)//(7-index)], 7-index)
    viable = upper_product(prefix, suffix) >= lower_depth

    # Seven times the deviation (in grid units) from index*pi/7.
    knots = [(0, 0, 0), (index, 7*a-180*GRID*index, 7*b-180*GRID*index)]
    for j,(left,right) in bounds.items():
        if index == j:
            viable &= (a < right) & (b > left)
            continue
        knots.append((j, 7*left-180*GRID*j, 7*right-180*GRID*j))
        gap = np.maximum(0, np.maximum(left-b, a-right))
        length = abs(index-j)
        arc = upper_power(cosine_high[gap//length], length)
        if j < index:
            past = upper_power(cosine_high[left//j], j)
            prefix = np.minimum(prefix, upper_product(past, arc))
        else:
            future = upper_power(cosine_high[(180*GRID-right)//(7-j)], 7-j)
            suffix = np.minimum(suffix, upper_product(arc, future))

    knots.append((7, 0, 0))
    knots.sort(key=lambda knot: knot[0])
    energy = 0
    for (j,lo,hi),(k,next_lo,next_hi) in zip(knots,knots[1:]):
        gap = np.maximum(0, np.maximum(next_lo-hi,lo-next_hi))
        energy += gap**2 * (420//(k-j))
    viable &= (energy <= energy_limit) & (upper_product(prefix, suffix) >= lower_depth)
    if not np.any(viable):
        return None

    a,b,prefix,suffix = (x[viable] for x in (a,b,prefix,suffix))
    cosine = cosine_low[b]
    sine_low = np.minimum(cosine_low[np.abs(90*GRID-a)], cosine_low[np.abs(90*GRID-b)])
    sine_high = cosine_high[np.maximum(0,np.maximum(90*GRID-b,a-90*GRID))]
    if index == 6:
        # -n_6 cos(alpha_6)=d. The fallback is harmless outside the lower hemisphere.
        prefix = np.minimum(prefix, ceil_div(upper_depth*SCALE, np.maximum(1,-cosine_high[a])))
    assert np.all(prefix > 0) and np.all(suffix > 0)
    return a,b,prefix,suffix,cosine,sine_low,sine_high


def radii(lower_depth, upper_depth, bounds, need_widths=True):
    _,cosine_high = cosine_table()
    delta = MAX_DEPTH*SCALE/lower_depth-1
    cotangent = trig(Fraction(180,7))[1]/trig(90-Fraction(180,7))[0]
    excess = ceil(delta*cotangent*SCALE)
    energy_limit = floor(2*delta*420*(7*GRID*180/PILO)**2)
    assert excess >= 0
    rows = [inclination_rows(i,bounds,lower_depth,upper_depth,energy_limit)
            for i in range(1,7)]
    if any(row is None for row in rows):
        return None

    # Take the physical horizontal component of the third normal as the x-axis.
    ref_a,ref_b,_,_,_,ref_sine,_ = rows[2]
    assert min(ref_sine)>0
    angles = [(int(min(row[0])),int(max(row[1]))) for row in rows]
    if not need_widths:
        return None,angles
    positive,negative = [],[]
    k = np.arange(HEIGHTS)[:,None]
    for i,(a,b,prefix,suffix,cosine,sine_low,sine_high) in enumerate(rows,1):
        distance = np.minimum(90*GRID, np.maximum(b-min(ref_a),max(ref_b)-a))
        sine_distance = cosine_high[90*GRID-distance]
        loss = upper_product(sine_distance,excess) + ceil_div(excess**2,2*SCALE)
        x_low = sine_low if i==3 else sine_low-ceil_div(loss*SCALE,min(ref_sine))
        assert min(x_low)>0
        reciprocal_hi = ceil_div(suffix*SCALE,lower_depth)
        reciprocal_lo = SCALE*SCALE//prefix
        positive_numerator = reciprocal_hi-cosine*np.where(cosine<0,k+1,k)//HEIGHTS
        positive_radius = ceil_div(positive_numerator*SCALE,x_low)
        negative_term = (cosine*np.where(cosine<0,k+1,k)*SCALE
                         // (HEIGHTS*np.where(cosine<0,lower_depth,upper_depth)))
        negative_radius = np.maximum(0,(reciprocal_lo+negative_term)*SCALE//sine_high)
        # Each b_i >= -d. This also treats the zero-width bottom exactly.
        negative_radius = np.maximum(negative_radius,
            (HEIGHTS-k-1)*SCALE*SCALE//(HEIGHTS*upper_product(prefix,sine_high)))
        positive.append(positive_radius.max(axis=1))
        negative.append(negative_radius.min(axis=1))
    table = np.concatenate((np.transpose(positive),np.transpose(negative)),axis=1)
    return table,angles
