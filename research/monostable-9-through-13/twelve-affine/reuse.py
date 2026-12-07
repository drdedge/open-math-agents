"""Share exact blocker proof subtrees across possible stable roots of one fixed body."""
from certify import Search

class SharedSearch(Search):
    def __init__(self,ids):
        super().__init__(ids)
        self.proofs={}
        self.deps={}
        self.reused=0

    def prove(self,used,remaining):
        key=frozenset(used)
        options=self.proofs.get(key,[])
        for touched,node in options:
            if touched<=remaining:
                self.reused+=1
                return node
        for touched,old in options:
            if isinstance(old,dict) and old.get('face') in remaining:
                i=old['face']
                node={'face':i,'children':[self.prove(used+[k],remaining-{i}) for k in self.faces[i]]}
                break
        else:
            node=super().prove(used,remaining)
        touched=set()
        if isinstance(node,dict) and 'face' in node:
            touched.add(node['face'])
            for child in node['children']:
                touched.update(self.deps[id(child)])
        # The parent Search sometimes repeats this call with an additional direction.
        # Keep the already registered object alive so its id cannot be reused.
        if id(node) not in self.deps:
            self.deps[id(node)]=frozenset(touched)
            self.proofs.setdefault(key,[]).append((frozenset(touched),node))
        return node
