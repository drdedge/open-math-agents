# A mixed-moment bound sensitive to both variances

If f and g are nonnegative affine functions with equal means under a compactly supported log-concave law, then

    4 E[fg] ≥ E[f²]+E[g²].

Use the dimension reduction in covariance.md, preserving the zero integral of f−g and a strictly negative integral of b=4fg−f²−g² if a counterexample existed. On a point with f=g, b≥0. It remains to verify the bound on a log-concave interval. Write m for the common mean, U∈[0,1] for the interval parameter, u=E[U], p=u(1−u), and v=Var(U). Constant cases are immediate.

Both centered slopes A and B of f and g lie in [−m/(1−u),m/u]. The mean of b is 2m²+(4AB−A²−B²)v. The coefficient of v is concave in each slope separately, so its minimum occurs at a corner of the slope box. With equal slopes it is nonnegative. At opposite endpoints it equals −m²(1+2p)/p². Thus it suffices to prove

    (1+2p)v ≤ 2p².

By the equal-mean two-crossing argument and interval smoothing in covariance.md, it suffices to establish this for the truncated exponential density proportional to exp(2tU), for any real t. When t=0 the uniform interval gives equality. Otherwise put a=coth(t)−1/t, so p=(1−a²)/4 and v=(1/t²−1/sinh²(t))/4. Multiply 8[2p²−(1+2p)v]=(1−a²)²−(3−a²)(1/t²−1/sinh²(t)) by the positive factor 8t⁴ sinh⁴(t). Expansion gives

    (2t²+2) cosh(4t) − 6t sinh(4t)
    + (8t⁴+16t²−8) cosh(2t) + (−8t³+12t) sinh(2t)
    − 8t⁴ − 18t² + 6.

All odd coefficients vanish, as do the constant, quadratic and quartic coefficients. For n≥3 the coefficient of t^(2n), multiplied by (2n)!/2^(2n), equals, with x=2n,

    4^n (x²−13x+16)/8  +  x(x−1)(x−2)(x−5)/2  + 4x(x−1)+6x−8.

At n=3,4 this is zero; at n=5 it equals 420. For n≥6 both the first term and the remaining sum are positive. This proves the interval inequality.

In the original face normalization T_ij=Σ_k H_k E_k[s_i s_j]=3+5 Cov(a_i·X,a_j·X), all slacks have mean one. The conclusion becomes the linear scalar factor **4T_ij−T_ii−T_jj+4≥0**. In particular C_ij≥(C_ii+C_jj−2)/4, improving the separate bound −1/3 whenever C_ii+C_jj>2/3. The four-dimensional wall bound also gives S_ki(2+C_ii+C_kk)≤16/5.
