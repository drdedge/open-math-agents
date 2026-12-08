from tree349 import *
def test(o,zcap):
    n,E,R,G,cs=tm(o,[0])
    for _,s in cs:R.append(r.raw((1,s[r.col(0,9)]),(zcap,s[0])))
    return n,E,R,G,cs
if __name__=='__main__':
 for a in sys.argv[1:]:
    p,c=a.split('/');cap=F(c);v=search(test(p,cap));print(a,bool(v),flush=True)
    if v:Path(f'/tmp/w349cap-{p}-{cap.numerator}-{cap.denominator}.gz').write_bytes(gzip.compress(json.dumps(v).encode()))
