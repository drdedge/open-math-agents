"""Physical reduction for capped centroid certificates with the root as sole source."""
from functools import cache

@cache
def size(tree):
    return 1 + sum(map(size,tree))

def canonical(children):
    return tuple(sorted(children,key=lambda child:(size(child),child)))

def compressions(tree, deficit, scale):
    # All root leaves have nonnegative root projection. Their total centroid
    # coefficient is at most 2/3, or at most 47/147 through depth six.
    leaves = tree.count(())
    outside_depths = []
    def depths(subtree, depth):
        outside_depths.append(depth)
        for child in subtree:
            depths(child, depth + 1)
    for child in tree:
        if child:
            depths(child, 1)
    outside = sorted((deficit[d] for d in outside_depths), reverse=True) + [0, 0]
    # If the root leaves had more than 10/27 of the mass, at most 17/27
    # would be available outside. Concentrating it on the two best labels
    # still must attain 1/3 of opposite projection.
    minimum = 1 if 10 * outside[0] + 7 * outside[1] <= 9 * scale else 2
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

def close(seeds, candidates, projection, edge_only=False):
    # Each step strictly decreases size. Every seed has a replayed certificate
    # whose sole non-Gram hypothesis is the capped representation of -root/3.
    from math import ceil
    scale = 10**8
    deficit = {d: ceil(scale * projection(d)) for d in range(1, max(candidates))}
    known = zero_leaf_closure(seeds)
    reduce = edge_compressions if edge_only else compressions
    for n in sorted(candidates):
        for tree in candidates[n]:
            if tree in known:
                continue
            if any(u in known for u in reduce(tree, deficit, scale)) or (
                    leaf_count(tree) > 6 and leaf_deletions(tree) <= known) or (
                    support_hull_excluded(tree, known, deficit, scale)):
                known.add(tree)
    return zero_leaf_closure(known)

def support_hull_excluded(tree, known, deficit, scale):
    """Check every possible support of an extreme capped root representation."""
    from itertools import combinations
    children = []
    depths = []

    def label(subtree, depth):
        node = len(children)
        children.append([])
        depths.append(depth)
        for child in subtree:
            children[node].append(label(child, depth + 1))
        return node

    label(tree, 0)
    labels = list(range(1, len(children)))
    leaves = [i for i in labels if not children[i]]
    limit = min(6, len(labels))
    scores = [0] + [deficit[d] for d in depths[1:]]

    def enough(support):
        top = sorted((scores[i] for i in support), reverse=True)[:3]
        return len(top) == 3 and 3 * (10 * top[0] + 10 * top[1] + 7 * top[2]) >= 27 * scale

    if not enough(labels):
        return True
    if len(leaves) <= limit:
        interior = sorted((i for i in labels if children[i]), key=scores.__getitem__, reverse=True)
        if enough(leaves + interior[:limit - len(leaves)]):
            # This support requires the entire tree. No deletion could exclude it.
            return False

    full = (1 << len(children)) - 1
    child_masks = [sum(1 << i for i in row) for row in children]
    @cache
    def shape(i, mask):
        return canonical(shape(j, mask) for j in children[i] if mask & (1 << j))

    seen = set()
    omitted_sets = []
    def visit(mask):
        if mask in seen:
            return
        seen.add(mask)
        if shape(0, mask) in known:
            omitted_sets.append(full ^ mask)
            return
        for i in labels:
            if mask & (1 << i) and not mask & child_masks[i]:
                visit(mask ^ (1 << i))

    visit(full)
    shape.cache_clear()
    for support in combinations(labels, limit):
        mask = sum(1 << i for i in support)
        if all(mask & omitted for omitted in omitted_sets) and enough(support):
            return False
    return True

@cache
def all_depths(tree):
    return (0, *(d + 1 for child in tree for d in all_depths(child)))

def edge_compressions(tree, deficit, scale):
    """Average sibling leaves in the closed blocker ball of their parent."""
    all_scores = sorted((deficit[d] for d in all_depths(tree) if d), reverse=True)

    def reduce_at(subtree, depth):
        leaves = subtree.count(())
        if leaves > 1:
            group = deficit[depth + 1]
            # Only labels with a larger possible deficit can improve on assigning
            # unit mass to labels bounded by 'group'. None of these is in the group.
            gains = [s - group for s in all_scores if s > group]
            copies = 3
            for k in (1, 2):
                residual = 27 - 10*k
                opposite = 27 * group
                for gain in gains:
                    take = min(10, residual)
                    opposite += take * gain
                    residual -= take
                    if not residual:
                        break
                if 3 * opposite < 27 * scale:
                    copies = k
                    break
            for k in range(copies, leaves):
                yield canonical([child for child in subtree if child] + [()] * k)
        for i, child in enumerate(subtree):
            for replacement in reduce_at(child, depth + 1):
                yield canonical((*subtree[:i], replacement, *subtree[i+1:]))

    yield from reduce_at(tree, 0)

def zero_leaf_closure(seeds):
    """A zero leaf at any parent extends every weak capped normal model."""
    known = set(seeds)
    frontier = list(known)
    while frontier:
        tree = frontier.pop()
        for smaller in leaf_deletions(tree):
            if smaller not in known:
                known.add(smaller)
                frontier.append(smaller)
    return known
