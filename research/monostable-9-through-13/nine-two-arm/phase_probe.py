import numpy as np
r=np.deg2rad
def levels(side):
    out=[]
    T=r(np.linspace(91,179,177))
    nmax=np.cos(T/4)**4
    nmin=(1/3)/(-np.cos(T)+side*.057*np.sin(T))
    ok=nmin<=nmax
    T=T[ok];nmin=nmin[ok];nmax=nmax[ok]
    for d in range(1,5):
        if d==4:
            out.append(np.column_stack([T,nmin,nmax,np.zeros(len(T))]));continue
        rows=[];j=4-d
        for th in r(np.arange(1,min(180,90*d),.5)):
            n=np.cos(th/d)**d
            m=nmin/np.cos((th-T)/j).clip(1e-8)**j
            ix=m<=n
            if not np.any(ix):continue
            dt=j*np.arccos((nmin[ix]/n).clip(0,1)**(1/j))
            c=(np.cos(dt)-np.cos(th)*np.cos(T[ix]))/np.sin(th)/np.sin(T[ix])
            rows.append((th,m[ix].min(),n,np.arccos(c.clip(-1,1)).max()))
        out.append(np.array(rows))
    return out
arms=[levels(0),levels(1)]
for k,A in enumerate(arms):
 B=arms[1-k]
 for i,X in enumerate(A):
  ax,nx,_,ph=X.T
  print('face',k,i+1,'max az',np.rad2deg(ph.max()))
  for j,Y in enumerate(B):
   if j<i:continue
   ay,_,ny,ps=Y.T
   ca=np.cos(np.maximum(0,r(155)-ph[:,None]-ps))
   dot=np.cos(ax)[:,None]*np.cos(ay)+np.sin(ax)[:,None]*np.sin(ay)*ca
   val=(dot*ny-nx[:,None]).max();print(' cross',j+1,round(val,3))
