from work395 import *
def tm(o,ss):
 order=list(map(int,o));tree=r.trees[349]
 n,E,R,G,old=r.first_moment_model(tree,7,ss,order);hz=n;n+=9*hz//55
 def proj(w,i):return {} if i==0 else {hz+9*(j//55)+i-1:c for j,c in w.items()}
 def ext(sl):return [*sl,*[proj(sl[0],i)for i in range(10)],sl[0]]
 X=ext([r.coord(i) for i in range(55)])
 cs=[(11,ext(s))for _,s in [(10,X[:55]),*old]]
 def st(row):return ext([r.coord(55*row+i) for i in range(55)])
 maps={};start=1
 for h in (-1,*ss):
    for k in range(10):
        if k!=h:maps[h,k]=st(start);start+=1
    gg={k:M for (a,k),M in maps.items() if a==h}
    for j in range(1,10):E.append(r.raw((-1,X[55+j]),*[(1,A[55+j])for A in gg.values()]))
    E.append(r.raw(*([(1,X[55+h])] if h>=0 else []),*[(1 if h<0 else 3,A[55+k])for k,A in gg.items()]))
 # Sum-mass lower bounds and subset moment comparison on the three sibling leaves.
 def mat(terms):return [r.raw(*[(c,A[i])for c,A in terms])for i in range(66)]
 subset=(7,8,9);H=[maps[-1,i] for i in subset];M=[maps[0,i] for i in subset]
 extra=[mat([(-F(341,456),X),*[(1,A) for A in M]]),mat([(-F(1,3),X),*[(1,A) for A in H]])]
 for sub in ((7,8),(7,9),(8,9),(6,7,8,9),(7,8,9)):
    for z in (F(2,3),F(3,4)):
        extterms=[(4*z**4/3,X),*[(5-16*z/3,maps[-1,i]) for i in sub],*[(-1,maps[0,i])for i in sub]];extra.append(mat(extterms))
    for h in ss:
        if h==0:continue
        extra.append(mat([(F(2,3),X),*[(-1,maps[0,i])for i in sub],*[(1,maps[h,i])for i in sub if h!=i]]))
 base=[v for v in R if all(k<55 for k in v)]
 for s in extra:
    cs.append((11,s))
    for q in base:R.append(r.raw(*[(c,s[i])for i,c in q.items()]))
 caps=[0,*([F(553,2000)]*4),F(1,4),F(27,100),*([F(705,2000)]*3)]
 for _,s in cs:
    w=s[0]
    for i,c in enumerate(caps[1:],1):R.append(r.raw((c,w),(1,s[r.col(0,i)]),(F(1,2),s[55+i])))
    for i in subset:R.append(r.raw((-F(39,140),w),(-1,s[r.col(0,i)]),(-F(1,2),s[55+i])))
    for j,sg,b in [(r.col(0,6),-1,F(5,16)),(61,1,F(13,100)),(60,1,0),(r.col(6,6),1,F(5,14)**2)]:
        R.append(r.raw((sg,s[j]),(-b,w)))
    R.append(r.raw((1,s[r.col(0,9)]),(-1,s[r.col(0,8)])))
 return n,E,R,G,cs
if __name__=='__main__':
 ss=tuple(map(int,sys.argv[1]))
 for o in sys.argv[2:]:
    z=search(tm(o,ss));print(o,bool(z),flush=True)
    if z:Path('/tmp/w349-'+sys.argv[1]+'-'+o+'.gz').write_bytes(gzip.compress(json.dumps(z).encode()))
