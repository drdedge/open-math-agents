# Concentration of the depth-five sibling normals

Consider an eleven-face blocker tree of depth five with unique vertices at depths three and four and at least three depth-five leaves. Normalize the polar root normal to a unit vector u. Write p for the depth-four normal, n=|p|, and E for the unit horizontal projection of p orthogonal to u. Set w=−u−E/2, L=√5/2 and c=p/2+nw/(2L). Let μ be any root-opposite probability mixture with mean −u/3 and cap 10/27 per normal, as supplied by the volume centroid. Let M be the total leaf mass and λᵢ=μᵢ/M on the depth-five leaves.

Every such realization satisfies

    Σ λᵢ |aᵢ−c|² < 1/125.
    Some distinct depth-five siblings have |aᵢ−aⱼ| < 9/50.

This condition restricts fourteen canonical shapes. Ten occur in the eleven-face physical frontier used in this search, namely 111, 215, 277, 349, 477, 539, 699, 819, 881 and 942. The condition allows arbitrarily close distinct normals and gives no new tree exclusion.

## Proof

The [tree 349 support proof](../ten-395-azimuth/README.md) applies verbatim up to its total leaf mass inequality. Its hypotheses there are precisely that the shallow group has depth at most two, the one depth-three vertex blocks p, and the remaining vertices are children of p. The existential height bound and predecessor sign proof do not use the number of leaves. Consequently E exists, every nonleaf has w-support below S=553/2000, every leaf has support below 705/2000 and M>341/456. Because S<1/3 and the full mean has w-support 1/3, the normalized leaf mean has support at least 1/3.

The open blocker ball gives |aᵢ−p/2|²<n²/4. On expanding the distance to c one obtains

    |aᵢ−c|² < (n/L) [ (w·p+nL)/2 − w·aᵢ ].

Write θ for the inclination of p to u, q=tan(θ/4), D=(1+q²)² and N=−1−2q+6q²+2q³−q⁴. Then w·p=nN/D and n≤1/D by the depth-four bound. The weighted mean squared distance is strictly below

    (n/L) [ n(N/D+L)/2 − 1/3 ].

The bracket is positive and N/D+L≥0, so replacing both occurrences of n by 1/D gives an upper bound. To show it is below 1/125, the replay certifies positivity of

    2LD³/125 + (2/3)D² − LD − N

throughout 0≤q≤1. It bounds L rationally on each occurrence and checks positive coefficients after rational substitution on twenty equal subintervals.

For independent λ-distributed leaves i,j, the mean squared difference is twice their variance, which is at most twice the mean squared distance to c. The probability of distinct indices is 1−Σλᵢ² ≥ 1−10/(27M). Conditioning on distinct indices thus gives mean squared separation below (2/125)/(1−10/(27M)) < (9/50)². At least one distinct pair has the stated separation.

Run `python -IBS replay.py` to verify the exact inequalities and enumerate all qualifying tree indices. The returned indices record conditional results.
