from tree349 import *
def strength(o):
 n,E,R,G,cs=tm(o,[0])
 def kappa(q):return (-1+6*q*q-q**4)/(4*q*(1-q*q))
 kl,ku=kappa(F(77,125)),kappa(F(821,1000))
 for _,s in cs:
    Z=lambda i:s[r.col(0,i)]
    R.append(r.raw((1,s[60]),(-kl,Z(5)),(-F(1,3)-kl/4,s[0])))
    R.append(r.raw((1,s[r.col(6,6)]),(-F(1,3),s[61]),(F(1,4),Z(6))))
    R.append(r.raw((1,s[60]),(-1,s[61]),(-kl,Z(5)),(kl,Z(6))))
    for j in (7,8,9):
        R.append(r.raw((-1,Z(j)),(-F(49,200),s[0])))
        if str(j) not in o and '6' not in o:continue
        before='6' not in o or str(j) in o and o.index(str(j))<o.index('6')
        k=kl if before else ku
        R.append(r.raw((1,s[55+j]),(-k,Z(6)),(k,Z(j))))
 return n,E,R,G,cs
if __name__=='__main__':
 for o in sys.argv[1:]:
    z=search(strength(o));print(o,bool(z),flush=True)
    if z:Path('/tmp/w349strong-'+o+'.gz').write_bytes(gzip.compress(json.dumps(z).encode()))
