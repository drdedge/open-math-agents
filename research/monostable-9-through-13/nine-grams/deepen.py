from robust import *
from search import separating_functional
def branch(fs,i,w,j):
    return [*fs,form(w,-E[i]-3*E[j]),*[form(w,E[k]-E[j])for k in range(N) if k!=j]]
def rec(fs,order,budget):
    z=leaf(fs)
    if z:return z
    for i in order:
        z=query(fs,i)
        if z:return z
    if budget<1:return
    _,gram=solve(fs,np.maximum(1,np.linalg.norm(fs,axis=(1,2))))
    split=separating_functional(gram)
    if split is None:return
    i,w=split
    kids=[]
    for k in range(N):
        z=rec(branch(fs,i,w,k),order,budget-1)
        if not z:return
        kids.append(z)
    return {'i':i,'w':w.tolist(),'min':True,'branches':kids}

def deep(tree,budget):
    fs=base(tree);children=[]
    for j in range(N):
        chain=[j]
        while chain[-1]:chain.append(tree[chain[-1]-1])
        order=list(dict.fromkeys([0,*reversed(chain),*range(N)]))
        z=rec(branch(fs,0,E[0],j),order,budget)
        if not z:return
        children.append(z)
    return {'i':0,'w':E[0].tolist(),'min':True,'branches':children}

if __name__=='__main__':
    trees=rooted_trees()
    with open(sys.argv[1],'a') as stream:
        for k in map(int,sys.argv[3:]):
            z=deep(trees[k],int(sys.argv[2]))
            print(k,height(trees[k]),bool(z),flush=True)
            if z:stream.write(json.dumps(dict(index=k,parents=trees[k],proof=z,mode='mixed'))+'\n');stream.flush()
