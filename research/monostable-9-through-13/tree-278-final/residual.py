from collections import defaultdict

def upper(residual, keys):
    """Return twelve times an upper bound for the exact normalized residual."""
    import moment_base
    if getattr(moment_base,'SHARPRES',False):
        from sharp_residual import upper as precise
        return precise(residual,keys)
    groups=defaultdict(list)
    for k,(_,a,b) in enumerate(keys[1:],1):
        groups[a,b].append(k)
    pairs=[(a,b) for a in range(9) for b in range(a,9)]
    total=0
    for t,(a,b) in enumerate(pairs):
        lo=hi=12*residual[t]
        for (i,j),blocks in groups.items():
            values=sorted(residual[45*k+t] for k in blocks)
            if i==j==0:
                # Masses have sum three and each is at most three quarters.
                lo+=9*sum(values[:4]);hi+=9*sum(values[-4:])
            elif i==0:
                # First moments sum to three. By Cauchy each is at most
                # sqrt((3/4)*6) < 9/4.
                lo+=27*values[0]+9*values[1];hi+=27*values[-1]+9*values[-2]
            elif i<0:
                # Cubic masses are nonnegative and total at most 4 times 6.
                lo+=288*min(0,values[0]);hi+=288*max(0,values[-1])
            elif i==j:
                # Sum of second moments lies in [10/3,6].
                lo+=min(40*values[0],72*values[0])
                hi+=max(40*values[-1],72*values[-1])
            else:
                lo+=72*min(0,values[0]);hi+=72*max(0,values[-1])
        if t==0:total+=hi
        elif a==b:total+=max(0,hi)
        else:total+=max(hi,-lo)
    return total
