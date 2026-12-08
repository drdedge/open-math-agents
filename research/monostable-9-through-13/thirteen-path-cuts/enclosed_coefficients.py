"""Conservative signed-64-bit intervals enclosing exact Bernstein coefficients."""
import numpy as np
from trace_planes import positive,sinks

def enclose(a):
    top=max(abs(int(a.min())),abs(int(a.max())))
    shift=max(0,top.bit_length()-51);scale=1<<shift
    lo=np.asarray(a//scale,dtype=np.int64);hi=np.asarray(-((-a)//scale),dtype=np.int64)
    return lo,hi
def split(pair,k):
    lo,hi=(np.moveaxis(a,k,0) for a in pair)
    if len(lo)==1:return pair,pair
    llo=[];rlo=[];lhi=[];rhi=[]
    for j in range(len(lo)):
        llo.append(lo[0]);rlo.append(lo[-1]);lhi.append(hi[0]);rhi.append(hi[-1])
        lo=(lo[1:]+lo[:-1])//2;hi=(hi[1:]+hi[:-1]+1)//2
    return tuple((np.moveaxis(np.stack(l),0,k),np.moveaxis(np.stack(h),0,k)) for l,h in ((llo,lhi),(rlo[::-1],rhi[::-1])))
def elevate(a,shape,upper):
    assert max(shape)<1024
    for axis,size in enumerate(shape):
        while a.shape[axis]<size:
            v=np.moveaxis(a,axis,0);n=len(v)
            interior=[((n-i)*v[i]+i*v[i-1]+(n-1 if upper else 0))//n for i in range(1,n)]
            a=np.moveaxis(np.stack([v[0],*interior,v[-1]]),0,axis)
    return a

def implied(f,g,sides,tops,omit,memo):
    shape=tuple(max(a,b) for a,b in zip(f.shape,g.shape))
    key=(id(g),shape)
    if key not in memo:memo[key]=elevate(g,shape,True)
    gg=memo[key];ff=elevate(f,shape,False)
    if np.any((ff<0)&(gg>=0)):return False
    neg=gg<0;pos=gg>0
    if not neg.any():return False
    low=max(0.,float(np.max(ff[neg]/gg[neg])))
    high=float(np.min(ff[pos]/gg[pos])) if pos.any() else float('inf')
    if high<low or high<=0:return False
    value=(low+high)*.5 if np.isfinite(high) else 2*low+1
    num,den=value.as_integer_ratio()
    residual=ff.astype(object)*den-gg.astype(object)*num
    return positive(residual,sides,tops,omit)

def prove(rows,phys,omit,root_sides,depth=21,maxnodes=10000,condition=False):
    count=0
    def dfs(rows,phys,sides,tops,level,known):
        nonlocal count
        count+=1
        if any(a[1].max()<0 for a in phys):return True
        relevant=[a[1] for a in phys if a[1].min()<0] if condition and level%3==0 else []
        memo={}
        pending=[]
        for i,row in rows:
            if any(a[1].max()<=0 for j,a in row):continue
            missing=[(j,a) for j,a in row if not positive(a[0],sides,tops,omit)]
            if relevant:missing=[(j,a) for j,a in missing if not any(implied(a[0],g,sides,tops,omit,memo) for g in relevant)]
            if missing:pending.append((i,missing))
            else:
                known+=1
                if known>=2:return True
        if known+sinks(pending)>=2:return True
        if count>=maxnodes or level>=depth or len(pending)+known<2:return False
        k=level%3
        half=[(i,[(j,split(a,k)) for j,a in row]) for i,row in pending];pp=[split(a,k) for a in phys]
        for side in (0,1):
            b=list(sides);l,h=sides[k];b[k]=(l,True) if side==0 else (True,h)
            top=list(tops);top[k]=top[k] and side==1
            if not dfs([(i,[(j,a[side]) for j,a in r]) for i,r in half],[a[side] for a in pp],b,top,level+1,known):return False
        return True
    return dfs([(i,[(j,enclose(a)) for j,a in row]) for i,row in rows],[enclose(a) for a in phys],root_sides,[True]*3,0,0),count
