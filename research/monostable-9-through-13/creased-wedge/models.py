from geometry import F,geom,dot
P=[(-330,217),(-412,93),(-441,-35),(-432,-157),(-391,-270),(-323,-370),(-229,-453),(-113,-512),(23,-543),(172,-537),(326,-488),(469,-394),(800,-4),(324,392),(69,432)]
def geometry(mask,i,j,k,sym,off=(0,0)):
    p=[v for l,v in enumerate(P)if mask>>l&1]; walls=[]
    for a,b in zip(p,p[1:]+p[:1]):
        n=(b[1]-a[1],a[0]-b[0]);walls.append((n,dot(n,a)))
    c=[sum(v[o] for v in p)/F(len(p))for o in range(2)]
    rows=[((*n,0),h)for l,(n,h)in enumerate(walls)if l not in (i,j)or (l==i and off[0])or(l==j and off[1])]
    for l,t,d in [(i,1,off[0]),(j,k,off[1])]:
        n,h=walls[l];rate=F(t)/(abs(n[0])+abs(n[1])); roof=tuple(rate*z for z in n)
        rows.append(((*roof,1),rate*h+d))
        if sym:rows.append(((*roof,-1),rate*h+d))
    # translate the origin to the interior before the exact moment integration.
    if not sym:rows.append(((0,0,-1),0))
    anchor=[*c,0 if sym else min(h-dot(n[:2],c)for n,h in rows if n[2]>0)/2]
    N,H=zip(*rows);B=[h-dot(n,anchor)for n,h in rows]
    return geom(range(len(rows)),N,B)
