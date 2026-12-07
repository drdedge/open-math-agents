import itertools
import json
from pathlib import Path
import sys
import warnings

import numpy as np
from scipy.optimize import linprog, OptimizeWarning

warnings.filterwarnings('ignore', category=OptimizeWarning)
N = 9
E = np.eye(N, dtype=int)
OPTIONS = {'threads': 1, 'dual_feasibility_tolerance': 1e-9, 'primal_feasibility_tolerance': 1e-9}


def rooted_trees():
    reps = {}
    for parents in itertools.product(*(range(i) for i in range(1, N))):
        def shape(i):
            return '(' + ''.join(sorted(shape(j) for j, p in enumerate(parents, 1) if p == i)) + ')'

        reps.setdefault(shape(0), parents)
    return sorted(reps.values(), key=lambda p: (height(p), p))


def height(parents):
    depths = [0]
    for p in parents:
        depths.append(depths[p] + 1)
    return max(depths)


def positive_definite(matrix):
    matrix = matrix.tolist()
    previous = 1
    for k in range(len(matrix)):
        pivot = matrix[k][k]
        if pivot <= 0:
            return False
        for i in range(k+1, len(matrix)):
            for j in range(i, len(matrix)):
                q, r = divmod(pivot*matrix[i][j] - matrix[i][k]*matrix[k][j], previous)
                if r:
                    raise ArithmeticError("inexact division")
                matrix[i][j] = matrix[j][i] = q
        previous = pivot
    return True


def form(a, b):
    return np.outer(a, b) + np.outer(b, a)


def initial_cuts():
    return np.array([*E, *(s*(E[i] + sign * E[j]) for i, j in itertools.combinations(range(N), 2)
                            for sign in (-1, 1) for s in (2**-.5,))])


def try_dual(forms, cuts):
    from conic import solve
    weights,gram=solve(forms,np.maximum(1,np.linalg.norm(forms,axis=(1,2))))
    if weights is not None:
        for scale in (10000,1000000,100000000,10000000000):
            integers=np.rint(scale*weights).astype(np.int64)
            matrix=-np.tensordot(integers,forms,axes=1)
            if positive_definite(matrix):
                return integers.tolist(),None,cuts
    return None,gram,cuts


def separating_functional(gram):
    best = None
    for i in range(N):
        rows = gram[:, i, None] + 3*gram
        scale = np.max(np.abs(rows))
        if scale < 1e-12:
            continue
        result = linprog([0]*N+[-1], A_ub=np.column_stack([-rows.T/scale, np.ones(N)]),
                         b_ub=np.zeros(N), bounds=[(-1, 1)]*N+[(None,None)],
                         options=OPTIONS, method='highs-ds')
        if not result.success or result.x[-1] <= 1e-8:
            continue
        for k in (2, 4, 8, 16, 32, 64, 128, 512, 2048, 8192):
            c = np.rint(k*result.x[:-1]).astype(int)
            margin = np.min(c @ rows) / (k * scale)
            if margin > result.x[-1]*.45:
                score = margin
                if best is None or best[0] < score:
                    best = (score, i, c)
                break
    return None if best is None else best[1:]


def solve_tree(parents, cap, force_root=True):
    forms = np.asarray([form(E[i], E[p]-E[i]) for i, p in enumerate(parents, 1)])
    depths = [0]
    for p in parents:
        depths.append(depths[p] + 1)
    extra = []
    for i, p in enumerate(parents, 1):
        for j, d in enumerate(depths):
            if d < depths[i] - 1:
                extra.append(form(E[i], E[i]-E[j]))
            elif d == depths[i] - 1 and j != p:
                extra.append(form(E[i], E[p]-E[j]))
    if extra:
        forms = np.concatenate([forms, extra])
    state = {'nodes': 0}

    def visit(forms, cuts, depth):
        state['nodes'] += 1
        bounded = state['nodes'] <= cap and depth <= 12
        if not bounded:
            return None
        if depth == 0 and force_root:
            split = 0, E[0]
        else:
            leaf, gram, cuts = try_dual(forms, cuts)
            if leaf is not None:
                return leaf
            if gram is None:
                return None
            split = separating_functional(gram)
            if split is None:
                state['candidate'] = gram.tolist()
                return None
        i, direction = split
        children = []
        for j in range(N):
            extra = form(direction, -E[i]-3*E[j])
            ordered=[form(direction,E[k]-E[j]) for k in range(N) if k!=j]
            proof = visit(np.concatenate([forms, [extra,*ordered]]), cuts, depth+1)
            if proof is None:
                return None
            children.append(proof)
        return {'i': i, 'w': direction.tolist(), 'branches': children}

    return visit(forms, initial_cuts(), 0), state


if __name__ == '__main__':
    tree_list = rooted_trees()
    start = int(sys.argv[1])
    end = int(sys.argv[2])
    cap = int(sys.argv[3])
    dest = Path(sys.argv[4])
    with dest.open('w') as f:
        for idx in range(start, min(end, len(tree_list))):
            parents = tree_list[idx]
            proof, state = solve_tree(parents, cap)
            print(idx, height(parents), parents, proof is not None, state['nodes'], 'candidate' in state, flush=True)
            f.write(json.dumps({'index':idx, 'parents': parents, 'proof':proof, 'state':state})+'\n')
            f.flush()
