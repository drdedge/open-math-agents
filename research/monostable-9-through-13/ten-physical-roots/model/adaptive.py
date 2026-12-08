"""Select the active source normals along the path to the negative root support."""
from focused import *
def solve_order(ids,scheme,check=False):
    for t in ids:
        p=trees[t];assert p in allowed;paths=B.paths(p)
        target=Path(__file__).with_name(f'path-{scheme}-{t}.gz')
        data=get(target) if target.exists()else{};seen=set()
        for j,path in enumerate(paths):
            sig=marked(p,j)
            if len(path)<=4 or sig in seen:continue
            seen.add(sig);out=[]
            for i in map(int,scheme):
                if i<4:q=path[i]
                elif i==4:q=next((k for k in range(1,10)if p[k-1]==0 and k!=path[1]),path[3])
                elif i==5:q=path[-1]
                else:q=path[-2]
                if q not in out:out.append(q)
            if check and str(j)not in data:continue
            m=model(p,j,out)
            if str(j)in data:assert certify(m,data[str(j)]);continue
            print(t,j,out,end=' ',flush=True);z=search(m);print('EXACT'if z else 'open',flush=True)
            if z:data[str(j)]=z;target.write_bytes(gzip.compress(json.dumps(data,separators=(',',':')).encode(),mtime=0))
        print(t,'closed',sorted(data),'FULL' if covered(p,map(int,data))else '',flush=True)
if __name__=='__main__':solve_order(list(map(int,sys.argv[3:])),sys.argv[2],sys.argv[1]=='check')
