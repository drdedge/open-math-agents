"""Six-orbit chain endpoint band, with all angular quantities in degrees."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from trig import F,GRID,trig,floor,ceil,PILO
from functools import lru_cache
import sys
@lru_cache(None)
def upper_step(delta,i):return min(F(1),max(0,trig(F(delta,GRID*i))[1]))**i
def coefficients(D):
    M=trig(F(180,7))[1]**7
    # Angular excess E <= log(M/D)/tan(pi/7) <= (M/D-1)/tan(pi/7).
    # Divide longitudinal coordinates by 2. For alpha_1 with sin(alpha_1)>1/4
    # this is a correction <= 2/tan(pi/7) (M/D-1).
    out=[];inv_tan=trig(F(180,7))[1]/trig(90-F(180,7))[0]
    for i in range(1,7):
        candidates=[]
        for k in range(180*GRID):
            ang=F(180*i,7);left=F(k,GRID);right=F(k+1,GRID)
            deficit=M/D-1
            dist=max(0,left-ang,ang-right)*PILO/180
            remainder=max(0,dist-inv_tan*deficit)
            if remainder**2>2*deficit*F(i*(7-i),7):continue
            h=upper_step(k,i);d=upper_step(180*GRID-k-1,7-i)
            if h*d<D:continue
            l=D/d;a,b=F(k,GRID),F(k+1,GRID)
            sl=min(trig(90-a)[0],trig(90-b)[0])
            sh=max(trig(90-a)[1],trig(90-b)[1]) if not a<=90<=b else F(1)
            if i==1:assert sl>F(1,4)
            cl,ch=trig(b)[0],trig(a)[1]
            blo=min(l*cl,h*cl);bhi=max(l*ch,h*ch)
            if i==6:blo=max(blo,-M);bhi=min(bhi,-D)
            eps=0 if i==1 else 2*h*inv_tan*(M/D-1)
            candidates.append((l*sl/2-eps,h*sh/2,blo,bhi))
        assert candidates
        out.append([floor(1024*min(r[0] for r in candidates)),ceil(1024*max(r[1] for r in candidates)),floor(1024*min(r[2] for r in candidates)),ceil(1024*max(r[3] for r in candidates))])
    return out
if __name__=='__main__':
    for row in coefficients(F(sys.argv[1])):print(*row)
