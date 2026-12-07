"""Physical reduction for capped centroid certificates with the root as sole source."""
from functools import cache

@cache
def size(tree):
    return 1 + sum(map(size,tree))

def canonical(children):
    return tuple(sorted(children,key=lambda child:(size(child),child)))

@cache
def height(tree):
    return max((1 + height(child) for child in tree), default=0)

def compressions(tree):
    # All root leaves have nonnegative root projection. Their total centroid
    # coefficient is at most 2/3, or at most 47/147 through depth six.
    leaves = tree.count(())
    minimum = 1 if height(tree) <= 6 else 2
    for count in range(minimum, leaves):
        yield canonical([child for child in tree if child]+[()]*count)
    # At a nonroot parent, keep at most six existing leaf normals with
    # repetition. This also works at the root, where two already suffice.
    for i,child in enumerate(tree):
        for reduced in compress_below(child):
            yield canonical([*tree[:i],reduced,*tree[i+1:]])

@cache
def compress_below(tree):
    out=set()
    leaves=tree.count(())
    for count in range(6, leaves):
        out.add(canonical([child for child in tree if child]+[()]*count))
    for i,child in enumerate(tree):
        for reduced in compress_below(child):
            out.add(canonical([*tree[:i],reduced,*tree[i+1:]]))
    return frozenset(out)

@cache
def leaf_count(tree):
    return sum(leaf_count(child) for child in tree) if tree else 1

@cache
def leaf_deletions(tree):
    out = set()
    for i,child in enumerate(tree):
        rest = tree[:i] + tree[i+1:]
        if not child:
            out.add(canonical(rest))
        else:
            out.update(canonical((*rest, smaller)) for smaller in leaf_deletions(child))
    return frozenset(out)

def close(seeds, candidates):
    # Each step strictly decreases size. Every seed has a replayed certificate
    # whose sole non-Gram hypothesis is the capped representation of -root/3.
    known=set(seeds)
    for n in sorted(candidates):
        for tree in candidates[n]:
            if tree in known:
                continue
            if any(u in known for u in compressions(tree)) or (
                    leaf_count(tree) > 6 and leaf_deletions(tree) <= known):
                known.add(tree)
    return known
