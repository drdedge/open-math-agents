"""Diagnose matrix localizers omitted from the SDP."""
from check import *
import numpy as np
for path in sys.argv[1:]:
    data=json.loads(gzip.decompress(Path(path).read_bytes()))
    keys,*_=model(data['j'],data['name'])
    x=np.array(data['numerators'],float).reshape(-1,45)/data['denominator']
    def matrix(key):
        M=np.zeros((9,9))
        for z,(i,j) in enumerate(tri):M[i,j]=M[j,i]=x[keys.index(key),z]
        return M
    small=[]
    for h in map(int,data['name'][1:]):
        for k in range(9):
            if h==k:continue
            H=matrix((k,0,0));S=matrix((k,0,h+1));T=matrix((k,h+1,h+1))
            small.append(np.linalg.eigvalsh(np.block([[H,S],[S,T]]))[0])
    print(path,min(small),sum(v<0 for v in small))
