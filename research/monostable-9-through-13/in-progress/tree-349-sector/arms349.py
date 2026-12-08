from strong349 import *
def arms(o):
    n,E,R,G,cs=strength(o)
    for _,s in cs:R.extend([r.raw((1,s[58]),(-F(8,25),s[0])),r.raw((1,s[59]),(-F(13,25),s[0]))])
    return n,E,R,G,cs
if __name__=='__main__':
 for o in sys.argv[1:]:
    v=search(arms(o));print(o,bool(v),flush=True)
    if v:Path('/tmp/w349arms-'+o+'.gz').write_bytes(gzip.compress(json.dumps(v).encode()))
