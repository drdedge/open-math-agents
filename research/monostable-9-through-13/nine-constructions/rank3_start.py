from search import *
d=json.loads((ROOT/'source-rank3.json').read_text())
a=np.array(d['points'],float)
a/=a[0,0]
scale=max(abs(a[:,2]))
a[:,2]/=scale
x=np.array([0.,np.log(scale),0.,0.,0.])
s,initial=score(a,x)
r,_,_=optimize(a,x,np.array(d['parents']),iterations=180,log_floor=-24.)
b=r.x[:27].reshape(9,3);m=r.x[27:32];t,optimized=score(b,m)
record=dict(scale=scale,original=initial,original_score=s,optimized=optimized,optimized_score=t)
if t>0:record['exact']=certify(optimized)
(ROOT/'rank3-start.json').write_text(json.dumps(record,separators=(',',':')))
print(s,t)
