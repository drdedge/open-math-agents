def orbit_key(parents,marked):
    def node(i):
        return '('+('*' if i==marked else '')+''.join(sorted(node(j)for j,p in enumerate(parents,1)if p==i))+')'
    return node(0)
