"""Enumerate simplicial polar face-incidence types via vertex splitting."""

from collections import defaultdict
from itertools import combinations, permutations, product


def cycle_link(faces, vertex):
    adjacency = defaultdict(list)
    for triangle in faces:
        if vertex in triangle:
            a, b = [i for i in triangle if i != vertex]
            adjacency[a].append(b)
            adjacency[b].append(a)
    assert all(len(v) == 2 for v in adjacency.values())
    first = min(adjacency)
    cycle = [first, min(adjacency[first])]
    while True:
        nxt = next(w for w in adjacency[cycle[-1]] if w != cycle[-2])
        if nxt == first:
            break
        assert nxt not in cycle
        cycle.append(nxt)
    assert len(cycle) == len(adjacency)
    return cycle


def degree_relabelings(faces, n):
    degree = [0] * n
    for triangle in faces:
        for i in triangle:
            degree[i] += 1
    groups = defaultdict(list)
    for i, d in enumerate(degree):
        groups[d].append(i)
    for per_group in product(*(permutations(groups[d]) for d in sorted(groups))):
        rename = [0] * n
        for new, old in enumerate(i for group in per_group for i in group):
            rename[old] = new
        yield rename


def relabel(faces, rename):
    return tuple(sorted(tuple(sorted(rename[i] for i in t)) for t in faces))


def canonical(faces, n):
    # Materialize once since relabelings and relabel both enumerate faces.
    faces = tuple(faces)
    return min(relabel(faces, rename) for rename in degree_relabelings(faces, n))


def automorphisms(faces, n):
    degree_ordered = dict.fromkeys(range(n), 0)
    for triangle in faces:
        for vertex in triangle:
            degree_ordered[vertex] += 1
    groups = defaultdict(list)
    for vertex, degree in degree_ordered.items():
        groups[degree].append(vertex)
    for choices in product(*(permutations(group) for group in groups.values())):
        rename = [0] * n
        for group, chosen in zip(groups.values(), choices, strict=True):
            for old, new in zip(group, chosen, strict=True):
                rename[old] = new
        if relabel(faces, rename) == faces:
            yield rename


def vertex_actions(faces, actions):
    locations = {face: j for j, face in enumerate(faces)}
    return [tuple(locations[tuple(sorted(rename[i] for i in t))] for t in faces)
            for rename in actions]


def apex_case_representatives(faces, n):
    """Represent the nonincident (primal vertex, face) pairs up to isomorphism."""
    actions = list(automorphisms(faces, n))
    vertex_permutations = vertex_actions(faces, actions)

    pending = {(j, i) for j, tri in enumerate(faces) for i in range(n) if i not in tri}
    while pending:
        j, i = min(pending)
        yield j, i
        for rename, permutation in zip(actions, vertex_permutations, strict=True):
            pending.discard((permutation[j], rename[i]))


def tetrahedron_representatives(faces, n):
    """Represent four primal vertices which could span an inscribed tetrahedron."""
    actions = vertex_actions(faces, automorphisms(faces, n))
    pending = {ids for ids in combinations(range(len(faces)), 4)
               if not set.intersection(*(set(faces[j]) for j in ids))}
    while pending:
        ids = min(pending)
        yield ids
        for rename in actions:
            pending.discard(tuple(sorted(rename[j] for j in ids)))


def vertex_splits(faces, vertex, n):
    link = cycle_link(faces, vertex)
    fixed = {t for t in faces if vertex not in t}
    for a, b in combinations(range(len(link)), 2):
        new = set(fixed)
        for i, x in enumerate(link):
            y = link[(i + 1) % len(link)]
            apex = n if a <= i < b else vertex
            new.add(tuple(sorted((apex, x, y))))
        new.add(tuple(sorted((vertex, n, link[a]))))
        new.add(tuple(sorted((vertex, n, link[b]))))
        assert len(new) == 2 * (n + 1) - 4
        yield new


def enumerations(max_vertices):
    types = {tuple(combinations(range(4), 3))}
    yield 4, sorted(types)
    for n in range(4, max_vertices):
        new = set()
        for faces in types:
            for vertex in range(n):
                for split in vertex_splits(faces, vertex, n):
                    new.add(canonical(split, n + 1))
        types = new
        yield n + 1, sorted(types)


if __name__ == "__main__":
    counts = []
    for n, types in enumerations(8):
        counts.append(len(types))
        print(f"{n} vertices: {len(types)} types")
    assert counts == [1, 1, 2, 5, 14]
    pair_cases = 0
    for i, faces in enumerate(types, 1):
        count = len(list(apex_case_representatives(faces, 8)))
        pair_cases += count
        print(i, " ".join("".join(map(str, t)) for t in faces), f"apex cases: {count}")
    assert pair_cases == 362
    print(f"{pair_cases} nonincident vertex-face cases up to incidence symmetry")
